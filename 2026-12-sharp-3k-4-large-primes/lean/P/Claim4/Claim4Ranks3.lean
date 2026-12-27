import P.Claim4.Claim4Ranks2
import P.Claim4.R2Main
import P.Claim4.R1Data

/-!
# Claim (4) with the corrected (R2): `claim4_of_ranks3`

`Trio.RankHyps3` is `Trio.RankHyps` with its third conjunct restricted to blocks of size `m = rank N₁(ζ^s)`
(statement finding of R2.lean); `six_of_ranks3` is `six_of_ranks` for it (the only use of that conjunct,
`minorP_dvd_run_extra`, takes `m = rank N₁(ζ^s)`: `minorP_dvd_run_extra'` exposes this).
`claim4_of_ranks3` is `claim4_of_ranks2` with (R2) proved (`Trio.r2_full`), so it needs only (R1) and `count`;
`claim4_of_count` adds (R1) from `Trio.r1_of_BData`, so claim (4) needs only `count` for pairs with `BData`.
-/

open Matrix Polynomial Module

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

namespace Trio

variable (Q : ℕ) [NeZero Q]

theorem minorP_dvd_run_extra' (MM : MatchedMinimum m₁ m₂ m₃) (ok : MM.T.GridOK Q) (R : ℕ) {n₀ : ℕ}
    (lj : Fin n₀ → Fin 3) (x : Fin 3 → ZMod Q → ℂ) (hx : ∀ l, x l ∈ Wspace Q (digits MM Q l) R)
    (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) (hy : ∀ j k, y j k ∈ Wspace Q (digits MM Q (lj j)) R)
    (D : Claim4.Adapted (MM.T.secBase Q n₀ x) (MM.T.secDir Q n₀ lj y)) (s : ZMod Q) (hs : s ∈ Srun Q R)
    (hcr : (MM.T.secBase Q n₀ x).rank ≤ ((MM.T.N1 Q (Grid.ell Q s) n₀ x).map (eval (Grid.ell Q s))).rank) :
    ∃ (m : ℕ) (c : Fin m → Idx m₁ m₂ m₃ × Aux n₀) (hc : Function.Injective c),
      (((MM.T.N1 Q (Grid.ell Q s) n₀ x).submatrix c c).map (eval (Grid.ell Q s))).det ≠ 0 ∧
      m = ((MM.T.N1 Q (Grid.ell Q s) n₀ x).map (eval (Grid.ell Q s))).rank ∧
      ∀ I J : Fin (D.r + D.Γ.rank) → Idx m₁ m₂ m₃ × Aux n₀,
        (X - Polynomial.C (Grid.ell Q s)) ^ (D.r + D.Γ.rank + D.Γ.rank -
          gamRoot Q MM.T (Grid.ell Q s) lj x y c hc) ∣ MM.T.minorP Q lj x y D.Γ.rank I J := by
  obtain ⟨h0, h1⟩ := run_hyps Q MM R lj x hx y hy s hs
  set B := (MM.T.N1 Q (Grid.ell Q s) n₀ x).map (eval (Grid.ell Q s))
  have hBalt : Bᵀ = -B := by
    rw [← Matrix.transpose_map, MM.T.N1_alt Q n₀ x ok h0]; ext; simp [B]
  obtain ⟨c, hcdet⟩ := Claim4.exists_principal_block B hBalt
  have hc := Claim4.injective_of_det_ne_zero B c c hcdet
  have eN := MM.T.secBase_eq_N1 Q ok n₀ x h0
  have eM := MM.T.secDir_eq_M1 Q ok n₀ lj y h1
  refine ⟨B.rank, c, hc, hcdet, rfl, fun I J => ?_⟩
  have hN₁ := MM.T.N1_alt Q n₀ x ok h0
  exact Claim4.minor_dvd_extra _ _ (Grid.ell Q s) hN₁ D eN eM c hc hcdet hcr rfl _ I J
    (MM.T.minorP_map Q ok lj x y D I J)


/-- `RankHyps` with the third conjunct restricted to blocks of size `rank N₁(ζ^s)` -/
def RankHyps3 (MM : MatchedMinimum m₁ m₂ m₃) (L : ℕ) {n₀ : ℕ} (lj : Fin n₀ → Fin 3) : Prop :=
  Generically fun c : SecVar Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) n₀ → ℂ =>
    (∀ D : Claim4.Adapted (MM.T.secBase Q n₀ (baseIn Q _ (digits MM Q) c))
        (MM.T.secDir Q n₀ lj (dirIn Q _ (digits MM Q) lj c)), MM.T.bGen * 2 ^ n₀ ≤ D.Γ.rank) ∧
    (∀ s ∈ Srun Q (⌊MM.T.A.mass * Q⌋₊ - L),
      (MM.T.secBase Q n₀ (baseIn Q _ (digits MM Q) c)).rank ≤
        ((MM.T.N1 Q (Grid.ell Q s) n₀ (baseIn Q _ (digits MM Q) c)).map (eval (Grid.ell Q s))).rank) ∧
    (∀ s ∈ Srun Q (⌊MM.T.A.mass * Q⌋₊ - L), ∀ (m : ℕ) (b : Fin m → Idx m₁ m₂ m₃ × Aux n₀)
      (hb : Function.Injective b),
      (((MM.T.N1 Q (Grid.ell Q s) n₀ (baseIn Q _ (digits MM Q) c)).submatrix b b).map (eval (Grid.ell Q s))).det ≠ 0 →
      m = ((MM.T.N1 Q (Grid.ell Q s) n₀ (baseIn Q _ (digits MM Q) c)).map (eval (Grid.ell Q s))).rank →
        gamRoot Q MM.T (Grid.ell Q s) lj (baseIn Q _ (digits MM Q) c) (dirIn Q _ (digits MM Q) lj c) b hb ≤
          MM.T.gGen * 2 ^ n₀)

/-- (R1) and the corrected (R2) -/
def RankHyps12 (MM : MatchedMinimum m₁ m₂ m₃) (L : ℕ) {n₀ : ℕ} (lj : Fin n₀ → Fin 3) : Prop :=
  (Generically fun c : SecVar Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) n₀ → ℂ =>
    ∀ D : Claim4.Adapted (MM.T.secBase Q n₀ (baseIn Q _ (digits MM Q) c))
        (MM.T.secDir Q n₀ lj (dirIn Q _ (digits MM Q) lj c)), MM.T.bGen * 2 ^ n₀ ≤ D.Γ.rank) ∧
  R2Full Q MM L lj

theorem rankHyps3_of (MM : MatchedMinimum m₁ m₂ m₃) (hsc : MM.T.ScalarTest) (L : ℕ) {n₀ : ℕ}
    (lj : Fin n₀ → Fin 3) (ok : MM.T.GridOK Q)
    (hsurj : ∀ s ∈ Srun Q (⌊MM.T.A.mass * Q⌋₊ - L), ∀ e ∈ zeroSum, ∀ p : Idx m₁ m₂ m₃ → ℂ,
      ∃ x : Fin 3 → ZMod Q → ℂ, (∀ l, x l ∈ Wspace Q (digits MM Q l) (⌊MM.T.A.mass * Q⌋₊ - L)) ∧
        Grid.Vz MM.T Q (fun l u => Grid.coefL Q u (x l)) (Grid.ell Q s) = e ∧
        ∀ l, listSum l (Grid.Pz MM.T Q (fun l u => Grid.coefL Q u (x l)) (Grid.ell Q s)) = listSum l p)
    (h2 : RankHyps12 Q MM L lj) : RankHyps3 Q MM L lj :=
  (((hcr_generic MM hsc Q _ ok hsurj n₀).comp' Sum.inl Sum.inl_injective).and (h2.1.and h2.2)).mono
    fun _ ⟨hcr, hβ, hγ⟩ => ⟨hβ, hcr, hγ⟩

theorem six_of_ranks3 (MM : MatchedMinimum m₁ m₂ m₃) (L : ℕ) (n₀ : ℕ) (lj : Fin n₀ → Fin 3)
    (ok : MM.T.GridOK Q) (hR : RankHyps3 Q MM L lj) :
    Generically fun c : SecVar Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) n₀ → ℂ =>
      (2 ^ n₀ : ℝ) * Q * (2 * (4 * MM.T.A.mass - 1) + ((MM.T.bGen : ℝ) - MM.T.gGen) * MM.T.A.mass) -
          2 ^ n₀ * ((L + 1) * (2 + MM.T.bGen + MM.T.gGen)) ≤
        MM.T.secSum Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) lj c := by
  set R := ⌊MM.T.A.mass * Q⌋₊ - L
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hRQ : R < Q := band_lt Q MM L hQ
  refine ((MM.T.exists_adapted_generic Q R (digits MM Q) n₀ lj).and hR).mono fun c ⟨hc, hβ, hcr, hgam⟩ => ?_
  obtain ⟨D⟩ := hc (dirIn Q R (digits MM Q) lj c) (dirIn_mem Q MM R lj c)
  set x := baseIn Q R (digits MM Q) c
  set y := dirIn Q R (digits MM Q) lj c
  set G := MM.T.gGen * 2 ^ n₀
  have hlow := sec_lower_gen Q MM ok R hRQ lj x y D (D.r + D.Γ.rank + D.Γ.rank - G) (fun s hs I J => by
    obtain ⟨m, b, hb, hdet, hm, hdvd⟩ := minorP_dvd_run_extra' Q MM ok R lj x (baseIn_mem Q MM R c) y
      (dirIn_mem Q MM R lj c) D s hs (hcr s hs)
    exact (pow_dvd_pow _ (by have := hgam s hs m b hb hdet hm; omega)).trans (hdvd I J))
  have hW := sum_degBound_aux Q MM ok n₀
  have hRge := band_ge Q MM L
  have hRle := band_le Q MM L
  have hb := hβ D
  set q := D.r + D.Γ.rank
  set β := D.Γ.rank
  set S := MM.T.secSum Q R (digits MM Q) lj c
  have hS : (((Q - R : ℕ) : ℤ) * ((q - 2 * 2 ^ n₀ : ℕ) : ℤ) + (R : ℤ) * ((q + β - G : ℕ) : ℤ) +
      2 * ∑ i : Idx m₁ m₂ m₃ × Aux n₀, (MM.T.degBound Q i.1 : ℤ) - (q : ℤ) * Q) ≤ (S : ℤ) := by
    simp only [S, secSum]; push_cast; exact hlow
  have hSr : (((Q - R : ℕ) : ℝ) * ((q - 2 * 2 ^ n₀ : ℕ) : ℝ) + (R : ℝ) * ((q + β - G : ℕ) : ℝ) +
      2 * ∑ i : Idx m₁ m₂ m₃ × Aux n₀, (MM.T.degBound Q i.1 : ℝ) - (q : ℝ) * Q) ≤ (S : ℝ) := by
    exact_mod_cast hS
  rw [hW, Nat.cast_sub hRQ.le] at hSr
  have hsub : ((q : ℝ) - 2 * 2 ^ n₀) ≤ ((q - 2 * 2 ^ n₀ : ℕ) : ℝ) := by
    rcases le_or_gt (2 * 2 ^ n₀) q with h | h
    · rw [Nat.cast_sub h]; push_cast; linarith
    · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero]
      have : (q : ℝ) < 2 * 2 ^ n₀ := by exact_mod_cast h
      linarith
  have hsub2 : ((q : ℝ) + β - G) ≤ ((q + β - G : ℕ) : ℝ) := by
    rcases le_or_gt G (q + β) with h | h
    · rw [Nat.cast_sub h]; push_cast; linarith
    · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero]
      have : (q : ℝ) + β < G := by exact_mod_cast h
      linarith
  have hQR : (0 : ℝ) ≤ (Q : ℝ) - R := by
    have : (R : ℝ) < Q := by exact_mod_cast hRQ
    linarith
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have h1 : ((Q : ℝ) - R) * ((q : ℝ) - 2 * 2 ^ n₀) ≤ ((Q : ℝ) - R) * ((q - 2 * 2 ^ n₀ : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hsub hQR
  have h1' : (R : ℝ) * ((q : ℝ) + β - G) ≤ (R : ℝ) * ((q + β - G : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hsub2 hR0
  have hν : (0 : ℝ) ≤ 2 ^ n₀ := by positivity
  have hβr : (MM.T.bGen : ℝ) * 2 ^ n₀ ≤ β := by exact_mod_cast hb
  have hGr : (G : ℝ) = MM.T.gGen * 2 ^ n₀ := by simp [G]
  -- `R (β − G) ≥ R (b − g) ν ≥ a Q (b − g) ν − (L+1)(b+g) ν`
  have h3 : (R : ℝ) * ((MM.T.bGen : ℝ) * 2 ^ n₀ - MM.T.gGen * 2 ^ n₀) ≤ (R : ℝ) * (β - G) := by
    apply mul_le_mul_of_nonneg_left _ hR0; rw [hGr]; linarith
  have hb0 : (0 : ℝ) ≤ MM.T.bGen := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ MM.T.gGen := Nat.cast_nonneg _
  have h4 : MM.T.A.mass * Q * ((MM.T.bGen : ℝ) - MM.T.gGen) - (L + 1) * (MM.T.bGen + MM.T.gGen) ≤
      (R : ℝ) * ((MM.T.bGen : ℝ) - MM.T.gGen) := by
    rcases le_total (MM.T.gGen : ℝ) MM.T.bGen with hbg | hbg
    · nlinarith
    · nlinarith
  have h4' : 2 ^ n₀ * (MM.T.A.mass * Q * ((MM.T.bGen : ℝ) - MM.T.gGen) - (L + 1) * (MM.T.bGen + MM.T.gGen)) ≤
      2 ^ n₀ * ((R : ℝ) * ((MM.T.bGen : ℝ) - MM.T.gGen)) := mul_le_mul_of_nonneg_left h4 hν
  have h2 : (2 : ℝ) ^ n₀ * (MM.T.A.mass * Q - L - 1) ≤ 2 ^ n₀ * (R : ℝ) := mul_le_mul_of_nonneg_left hRge hν
  nlinarith

end Trio

theorem claim4_of_ranks3 (MM : MatchedMinimum m₁ m₂ m₃)
    (hc1 : twoR MM.T = twoK MM.T + 2 ∧ jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0)
    (hleaf : MM.T.LeafFacts) (hsc : MM.T.ScalarTest) (n₀ : ℕ) (lj : Fin n₀ → Fin 3)
    (hR1 : ∃ L₁ q₁ : ℕ, 0 < q₁ ∧ ∀ L ≥ L₁, ∀ Q, ∀ [NeZero Q], q₁ ∣ Q → MM.T.GridOK Q →
      Generically fun c : Trio.SecVar Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) n₀ → ℂ =>
        ∀ D : Claim4.Adapted (MM.T.secBase Q n₀ (Trio.baseIn Q _ (digits MM Q) c))
            (MM.T.secDir Q n₀ lj (Trio.dirIn Q _ (digits MM Q) lj c)),
          MM.T.bGen * 2 ^ n₀ ≤ D.Γ.rank)
    (hcount : ∃ L₁ q₁ : ℕ, 0 < q₁ ∧ ∀ L ≥ L₁, MM.T.gGen = MM.T.bGen → MM.T.bEGen < MM.T.gGen →
      ∃ C : ℝ, ∀ Q, ∀ [NeZero Q], q₁ ∣ Q → MM.T.GridOK Q →
        Generically fun c : Trio.SecVar Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) n₀ → ℂ =>
          (MM.T.secSum Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) lj c : ℝ) ≤ C) :
    Claim4Stmt MM.T := by
  classical
  obtain ⟨L₀, hL₀⟩ := upper_of_claim1' MM hc1
  obtain ⟨LR1, qR1, hqR1, hR1'⟩ := hR1
  obtain ⟨LR2, qR2, hqR2, hR2'⟩ := Trio.r2_full MM hsc lj
  have hR : ∃ L₁ q₁ : ℕ, 0 < q₁ ∧ ∀ L ≥ L₁, ∀ Q, ∀ [NeZero Q], q₁ ∣ Q → MM.T.GridOK Q →
      Trio.RankHyps12 Q MM L lj := ⟨LR1 + LR2, qR1 * qR2, by positivity, fun L hL Q _ hq ok =>
    ⟨hR1' L (by omega) Q (dvd_trans (dvd_mul_right _ _) hq) ok,
      hR2' L (by omega) Q (dvd_trans (dvd_mul_left _ _) hq) ok⟩⟩
  obtain ⟨LR, qR, hqR, hR'⟩ := hR
  obtain ⟨LC, qC, hqC, hC'⟩ := hcount
  obtain ⟨LS, qS, hqS, hS'⟩ := hsurj_of_sim MM
  set L := L₀ + LR + LC + LS
  obtain ⟨q, Cu, hq, hup⟩ := hL₀ L (by omega)
  set a := MM.T.A.mass
  set b := MM.T.bGen
  set g := MM.T.gGen
  set Cs : ℝ := 2 ^ n₀ * ((L + 1) * (2 + b + g))
  set Cc : ℝ := if h : g = b ∧ MM.T.bEGen < g then (hC' L (by omega) h.1 h.2).choose else 0
  set q' := q * qR * qC * qS
  have key : ∀ Q (hQ : 0 < Q), q' ∣ Q → haveI : NeZero Q := ⟨hQ.ne'⟩
      ∃ c : Trio.SecVar Q (⌊a * Q⌋₊ - L) (digits MM Q) n₀ → ℂ,
        ((2 ^ n₀ : ℝ) * Q * (2 * (4 * a - 1) + ((b : ℝ) - g) * a) - Cs ≤
          MM.T.secSum Q (⌊a * Q⌋₊ - L) (digits MM Q) lj c) ∧
        ((MM.T.secSum Q (⌊a * Q⌋₊ - L) (digits MM Q) lj c : ℝ) ≤ 2 ^ n₀ * Q * a + 2 ^ n₀ * Cu) ∧
        (g = b ∧ MM.T.bEGen < g → (MM.T.secSum Q (⌊a * Q⌋₊ - L) (digits MM Q) lj c : ℝ) ≤ Cc) := by
    intro Q hQ hqQ
    haveI : NeZero Q := ⟨hQ.ne'⟩
    have hq1 : q ∣ Q := dvd_trans ⟨qR * qC * qS, by ring⟩ hqQ
    have hq2 : qR ∣ Q := dvd_trans ⟨q * qC * qS, by ring⟩ hqQ
    have hq3 : qC ∣ Q := dvd_trans ⟨q * qR * qS, by ring⟩ hqQ
    have hq4 : qS ∣ Q := dvd_trans ⟨q * qR * qC, by ring⟩ hqQ
    obtain ⟨ok, hgen⟩ := hup Q hq1
    have hRk := Trio.rankHyps3_of Q MM hsc L lj ok (hS' L (by omega) Q hq4) (hR' L (by omega) Q hq2 ok)
    have h6 := Trio.six_of_ranks3 Q MM L n₀ lj ok hRk
    have hU : Generically fun c : Trio.SecVar Q (⌊a * Q⌋₊ - L) (digits MM Q) n₀ → ℂ =>
        (MM.T.secSum Q (⌊a * Q⌋₊ - L) (digits MM Q) lj c : ℝ) ≤ 2 ^ n₀ * Q * a + 2 ^ n₀ * Cu := by
      refine (hgen.comp' Sum.inl Sum.inl_injective).mono fun c hc => ?_
      have := secSum_le MM Q (⌊a * Q⌋₊ - L) lj c ((2 ^ n₀ * Q * a + 2 ^ n₀ * Cu) / 2) (fun y => by
        have := hc n₀ lj y
        simp only [Nat.cast_pow, Nat.cast_ofNat] at this
        have e : 2 * ((2 ^ n₀ * Q * a + 2 ^ n₀ * Cu) / 2) = 2 ^ n₀ * Q * a + 2 ^ n₀ * Cu := by ring
        rw [e]
        exact this)
      have e : 2 * ((2 ^ n₀ * Q * a + 2 ^ n₀ * Cu) / 2) = (2 : ℝ) ^ n₀ * Q * a + 2 ^ n₀ * Cu := by ring
      rw [e] at this
      exact this
    have hC : Generically fun c : Trio.SecVar Q (⌊a * Q⌋₊ - L) (digits MM Q) n₀ → ℂ =>
        g = b ∧ MM.T.bEGen < g → (MM.T.secSum Q (⌊a * Q⌋₊ - L) (digits MM Q) lj c : ℝ) ≤ Cc := by
      by_cases h : g = b ∧ MM.T.bEGen < g
      · have := (hC' L (by omega) h.1 h.2).choose_spec Q hq3 ok
        refine this.mono fun c hc _ => ?_
        simp only [Cc, dif_pos h]; exact hc
      · exact generically_true.mono fun c _ hh => absurd hh h
    exact (h6.and (hU.and hC)).exists
  set n : ℕ → ℕ := fun Q => if h : 0 < Q ∧ q' ∣ Q then
    haveI : NeZero Q := ⟨h.1.ne'⟩
    MM.T.secSum Q (⌊a * Q⌋₊ - L) (digits MM Q) lj (key Q h.1 h.2).choose else 0
  have hn : ∀ Q (h : 0 < Q ∧ q' ∣ Q), n Q = (haveI : NeZero Q := ⟨h.1.ne'⟩
      MM.T.secSum Q (⌊a * Q⌋₊ - L) (digits MM Q) lj (key Q h.1 h.2).choose) := fun Q h => by
    simp only [n, dif_pos h]
  have hq' : 0 < q' := by positivity
  refine claim4_of_data MM.T MM.quarter_lt
    { leaf := hleaf
      g_le_b := MM.T.gGen_le_bGen hsc
      N := 2 ^ n₀
      N_pos := by positivity
      S := {Q | 0 < Q ∧ q' ∣ Q}
      S_unbounded := fun M => ⟨q' * (M + 1), ⟨by positivity, dvd_mul_right _ _⟩, by nlinarith⟩
      n := n
      six := ⟨Cs, fun Q hQ => by
        rw [hn Q hQ]
        have := (key Q hQ.1 hQ.2).choose_spec.1
        push_cast; exact this⟩
      upper := ⟨2 ^ n₀ * Cu, fun Q hQ => by
        rw [hn Q hQ]
        have := (key Q hQ.1 hQ.2).choose_spec.2.1
        push_cast; exact this⟩
      count := fun h1 h2 => ⟨Cc, fun Q hQ => by
        rw [hn Q hQ]
        exact (key Q hQ.1 hQ.2).choose_spec.2.2 ⟨h1, h2⟩⟩ }

/-- the `count` input for the pairs `lj` (as in `claim4_of_ranks2`) -/
def CountHyp (MM : MatchedMinimum m₁ m₂ m₃) {n₀ : ℕ} (lj : Fin n₀ → Fin 3) : Prop :=
  ∃ L₁ q₁ : ℕ, 0 < q₁ ∧ ∀ L ≥ L₁, MM.T.gGen = MM.T.bGen → MM.T.bEGen < MM.T.gGen →
    ∃ C : ℝ, ∀ Q, ∀ [NeZero Q], q₁ ∣ Q → MM.T.GridOK Q →
      Generically fun c : Trio.SecVar Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) n₀ → ℂ =>
        (MM.T.secSum Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) lj c : ℝ) ≤ C

/-- **claim (4) from claim (1), the leaf facts, the scalar test and `count`** for pairs carrying the
`b_D`-attaining data -/
theorem claim4_of_count (MM : MatchedMinimum m₁ m₂ m₃)
    (hc1 : twoR MM.T = twoK MM.T + 2 ∧ jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0)
    (hleaf : MM.T.LeafFacts) (hsc : MM.T.ScalarTest) {n₀ : ℕ} {lj : Fin n₀ → Fin 3}
    (hB : MM.T.BData lj) (hcount : CountHyp MM lj) : Claim4Stmt MM.T :=
  claim4_of_ranks3 MM hc1 hleaf hsc n₀ lj (Trio.r1_of_BData MM hB) hcount

/-- **the open input of claim (4)** after (R1) and (R2): `count` for pairs carrying the `b_D`-attaining data
(this replaces `Claim4Open` of the assembler, whose `RankHyps2` asks (R2) for blocks of every size) -/
def Claim4Open' (MM : MatchedMinimum m₁ m₂ m₃) : Prop :=
  ∃ (n₀ : ℕ) (lj : Fin n₀ → Fin 3), MM.T.BData lj ∧ CountHyp MM lj

theorem claim4_of_open' (MM : MatchedMinimum m₁ m₂ m₃)
    (hc1 : twoR MM.T = twoK MM.T + 2 ∧ jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0)
    (hleaf : MM.T.LeafFacts) (hsc : MM.T.ScalarTest) (h : Claim4Open' MM) : Claim4Stmt MM.T := by
  obtain ⟨n₀, lj, hB, hC⟩ := h
  exact claim4_of_count MM hc1 hleaf hsc hB hC

end Circle
