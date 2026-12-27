import P.Claim4.SixExtra

/-!
# `six` of claim (4) (paper Prop. bg, lower bound, two-sided)

For a matched minimum, a band `L ≥ 2M`, `n₀` pairs on lists `lj`, every order `Q` with `GridOK` and generic
coefficients `c` of the base input and the directions (`Trio.SecVar`), with `R = ⌊aQ⌋ − L`, `ν = 2^{n₀}` and
`secSum Q c = dim secSpace(x, y) + dim secSpace(x, y^swap)` (`n_R + n_L`):

* **`six_base`** (no further hypothesis): `ν Q (8a − 2) − 2ν(L + 1) ≤ secSum`; this is `six` of `Claim4Grid` when
  `g = b_D` (the extra order at the run roots is not used, only (O1) and the base order `q` of (O2));
* **`six_of_ranks`**: from the two rank identifications of the source, stated as generic hypotheses
  (`RankB`: `rank Γ ≥ b_D ν` over `ℂ(T)`, Lemma gridgeneric; `RankRoot`: constant rank of the scalar part and
  `rank Γ(0) ≤ g ν` at every run root, (O2) with B2.8), the full inequality of `Claim4Grid.six`:
  `ν Q (2(4a − 1) + (b_D − g) a) − C ≤ secSum`.
-/

open Matrix Polynomial Module

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

namespace Trio

variable (Q : ℕ) [NeZero Q]

/-- `n_R + n_L` for the inputs of coefficients `c` -/
def secSum (T : Trio m₁ m₂ m₃) (R : ℕ) (X0 : Fin 3 → Finset (ZMod Q)) {n₀ : ℕ} (lj : Fin n₀ → Fin 3)
    (c : SecVar Q R X0 n₀ → ℂ) : ℕ :=
  finrank ℂ (T.secSpace Q n₀ lj (baseIn Q R X0 c) (dirIn Q R X0 lj c)) +
    finrank ℂ (T.secSpace Q n₀ lj (baseIn Q R X0 c) (swapDir Q (dirIn Q R X0 lj c)))

/-- the lower bound with any order `A` at the run roots -/
theorem sec_lower_gen (MM : MatchedMinimum m₁ m₂ m₃) (ok : MM.T.GridOK Q) (R : ℕ) (hRQ : R < Q) {n₀ : ℕ}
    (lj : Fin n₀ → Fin 3) (x : Fin 3 → ZMod Q → ℂ) (y : Fin n₀ → Fin 2 → ZMod Q → ℂ)
    (D : Claim4.Adapted (MM.T.secBase Q n₀ x) (MM.T.secDir Q n₀ lj y)) (A : ℕ)
    (hA : ∀ s ∈ Srun Q R, ∀ I J : Fin (D.r + D.Γ.rank) → Idx m₁ m₂ m₃ × Aux n₀,
      (X - Polynomial.C (Grid.ell Q s)) ^ A ∣ MM.T.minorP Q lj x y D.Γ.rank I J) :
    ((Q - R : ℕ) : ℤ) * ((D.r + D.Γ.rank - 2 * 2 ^ n₀ : ℕ) : ℤ) + (R : ℤ) * A +
        2 * ∑ i : Idx m₁ m₂ m₃ × Aux n₀, (MM.T.degBound Q i.1 : ℤ) - ((D.r + D.Γ.rank : ℕ) : ℤ) * Q ≤
      finrank ℂ (MM.T.secSpace Q n₀ lj x y) + finrank ℂ (MM.T.secSpace Q n₀ lj x (swapDir Q y)) := by
  classical
  set q := D.r + D.Γ.rank
  set ord : ZMod Q → ℕ := fun n => if n ∈ Srun Q R then A else q - 2 * 2 ^ n₀
  have hord : ∀ n (I J : Fin q → Idx m₁ m₂ m₃ × Aux n₀),
      (X - Polynomial.C (Grid.ell Q n)) ^ ord n ∣ MM.T.minorP Q lj x y D.Γ.rank I J := by
    intro n I J
    by_cases hn : n ∈ Srun Q R
    · simp only [ord, if_pos hn]; exact hA n hn I J
    · simp only [ord, if_neg hn]
      exact MM.T.minorP_dvd_root Q MM.liftAvoid lj x y _ I J n
  have main := MM.T.sec_lower Q ok MM.liftAvoid lj x y D ord hord
  have hsum : (∑ n, (ord n : ℤ)) = (R : ℤ) * A + ((Q - R : ℕ) : ℤ) * ((q - 2 * 2 ^ n₀ : ℕ) : ℤ) := by
    simp only [ord, Nat.cast_ite]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, card_run Q R hRQ]
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod Q)))
      (fun n : ZMod Q => n ∈ Srun Q R)
    rw [Finset.card_univ, ZMod.card, card_run Q R hRQ] at h2
    rw [show (Finset.univ.filter fun n : ZMod Q => ¬ n ∈ Srun Q R).card = Q - R by omega]
  rw [hsum] at main
  linarith

/-- `∑_v W*_v = 3aQ` at `GridOK` orders of a matched minimum -/
theorem sum_degBound (MM : MatchedMinimum m₁ m₂ m₃) (ok : MM.T.GridOK Q) :
    (∑ v : Idx m₁ m₂ m₃, (MM.T.degBound Q v : ℝ)) = 3 * Q * MM.T.A.mass := by
  have h : ∀ v, (MM.T.degBound Q v : ℝ) = Q * MM.T.endOf v - Q * MM.T.startOf v := by
    intro v
    have := MM.T.degBound_eq Q ok v
    have e : ((MM.T.degBound Q v : ℤ) : ℝ) = ((MM.T.topOf Q v - MM.T.shiftOf Q v : ℤ) : ℝ) := by rw [this]
    push_cast at e
    rw [e, topOf, ok.he v, ok.hb v]
  simp only [h]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hB : MM.T.B.mass = MM.T.A.mass := MM.balanced.1.symm
  have hC : MM.T.C.mass = MM.T.A.mass := MM.balanced.2.symm.trans MM.balanced.1.symm
  simp only [Trio.endOf, Trio.startOf, ← mul_sub, ← Finset.mul_sum]
  rw [show ∑ i, (MM.T.A.e i - MM.T.A.b i) = MM.T.A.mass from rfl,
    show ∑ i, (MM.T.B.e i - MM.T.B.b i) = MM.T.B.mass from rfl,
    show ∑ i, (MM.T.C.e i - MM.T.C.b i) = MM.T.C.mass from rfl, hB, hC]
  ring

theorem sum_degBound_aux (MM : MatchedMinimum m₁ m₂ m₃) (ok : MM.T.GridOK Q) (n₀ : ℕ) :
    (∑ i : Idx m₁ m₂ m₃ × Aux n₀, (MM.T.degBound Q i.1 : ℝ)) = 2 ^ n₀ * (3 * Q * MM.T.A.mass) := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, sum_degBound Q MM ok, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast; ring

/-- the band is smaller than the order -/
theorem band_lt (MM : MatchedMinimum m₁ m₂ m₃) (L : ℕ) (hQ : 0 < Q) : ⌊MM.T.A.mass * Q⌋₊ - L < Q := by
  have ha : MM.T.A.mass ≤ 1 / 3 := MM.le_third
  have ha0 : 0 ≤ MM.T.A.mass := by have := MM.quarter_lt; linarith
  have h1 : (⌊MM.T.A.mass * Q⌋₊ : ℝ) ≤ MM.T.A.mass * Q := Nat.floor_le (by positivity)
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have : (⌊MM.T.A.mass * Q⌋₊ : ℝ) < Q := by nlinarith
  have : ⌊MM.T.A.mass * Q⌋₊ < Q := by exact_mod_cast this
  omega

theorem band_ge (MM : MatchedMinimum m₁ m₂ m₃) (L : ℕ) :
    MM.T.A.mass * Q - L - 1 ≤ ((⌊MM.T.A.mass * Q⌋₊ - L : ℕ) : ℝ) := by
  have h1 := Nat.lt_floor_add_one (MM.T.A.mass * Q)
  rcases le_or_gt L ⌊MM.T.A.mass * Q⌋₊ with h | h
  · rw [Nat.cast_sub h]; linarith
  · have : ⌊MM.T.A.mass * Q⌋₊ - L = 0 := by omega
    rw [this, Nat.cast_zero]
    have : (⌊MM.T.A.mass * Q⌋₊ : ℝ) + 1 ≤ L := by exact_mod_cast h
    linarith

theorem band_le (MM : MatchedMinimum m₁ m₂ m₃) (L : ℕ) :
    ((⌊MM.T.A.mass * Q⌋₊ - L : ℕ) : ℝ) ≤ MM.T.A.mass * Q := by
  have ha0 : 0 ≤ MM.T.A.mass := by have := MM.quarter_lt; linarith
  have h1 : (⌊MM.T.A.mass * Q⌋₊ : ℝ) ≤ MM.T.A.mass * Q := Nat.floor_le (by positivity)
  have : ((⌊MM.T.A.mass * Q⌋₊ - L : ℕ) : ℝ) ≤ ⌊MM.T.A.mass * Q⌋₊ := by exact_mod_cast Nat.sub_le _ _
  linarith

/-- the inputs of the coefficients lie in `W` -/
theorem baseIn_mem (MM : MatchedMinimum m₁ m₂ m₃) (R : ℕ) {n₀ : ℕ} (c : SecVar Q R (digits MM Q) n₀ → ℂ) (l : Fin 3) :
    baseIn Q R (digits MM Q) c l ∈ Wspace Q (digits MM Q l) R := inputsOf_mem Q R _ _ l

theorem dirIn_mem (MM : MatchedMinimum m₁ m₂ m₃) (R : ℕ) {n₀ : ℕ} (lj : Fin n₀ → Fin 3)
    (c : SecVar Q R (digits MM Q) n₀ → ℂ) (j : Fin n₀) (k : Fin 2) :
    dirIn Q R (digits MM Q) lj c j k ∈ Wspace Q (digits MM Q (lj j)) R := inputsOf_mem Q R _ _ (lj j)

/-- **`six`, base form**: no hypothesis beyond `GridOK` (the order `q` at the run roots only) -/
theorem six_base (MM : MatchedMinimum m₁ m₂ m₃) (L : ℕ) (n₀ : ℕ) (lj : Fin n₀ → Fin 3)
    (ok : MM.T.GridOK Q) :
    Generically fun c : SecVar Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) n₀ → ℂ =>
      (2 ^ n₀ : ℝ) * Q * (2 * (4 * MM.T.A.mass - 1)) - 2 ^ n₀ * (2 * (L + 1)) ≤
        MM.T.secSum Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) lj c := by
  set R := ⌊MM.T.A.mass * Q⌋₊ - L
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hRQ : R < Q := band_lt Q MM L hQ
  refine (MM.T.exists_adapted_generic Q R (digits MM Q) n₀ lj).mono fun c hc => ?_
  obtain ⟨D⟩ := hc (dirIn Q R (digits MM Q) lj c) (dirIn_mem Q MM R lj c)
  set x := baseIn Q R (digits MM Q) c
  set y := dirIn Q R (digits MM Q) lj c
  have hlow := sec_lower_gen Q MM ok R hRQ lj x y D (D.r + D.Γ.rank) (fun s hs I J =>
    minorP_dvd_run Q MM R lj x (baseIn_mem Q MM R c) y (dirIn_mem Q MM R lj c) _ I J s hs)
  have hW := sum_degBound_aux Q MM ok n₀
  have hRge := band_ge Q MM L
  have hRle := band_le Q MM L
  set q := D.r + D.Γ.rank
  set S := MM.T.secSum Q R (digits MM Q) lj c
  have hS : (((Q - R : ℕ) : ℤ) * ((q - 2 * 2 ^ n₀ : ℕ) : ℤ) + (R : ℤ) * q +
      2 * ∑ i : Idx m₁ m₂ m₃ × Aux n₀, (MM.T.degBound Q i.1 : ℤ) - (q : ℤ) * Q) ≤ (S : ℤ) := by
    simp only [S, secSum]; push_cast; exact hlow
  have hSr : (((Q - R : ℕ) : ℝ) * ((q - 2 * 2 ^ n₀ : ℕ) : ℝ) + (R : ℝ) * q +
      2 * ∑ i : Idx m₁ m₂ m₃ × Aux n₀, (MM.T.degBound Q i.1 : ℝ) - (q : ℝ) * Q) ≤ (S : ℝ) := by
    exact_mod_cast hS
  rw [hW, Nat.cast_sub hRQ.le] at hSr
  have hsub : ((q : ℝ) - 2 * 2 ^ n₀) ≤ ((q - 2 * 2 ^ n₀ : ℕ) : ℝ) := by
    rcases le_or_gt (2 * 2 ^ n₀) q with h | h
    · rw [Nat.cast_sub h]; push_cast; linarith
    · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero]
      have : (q : ℝ) < 2 * 2 ^ n₀ := by exact_mod_cast h
      linarith
  have hQR : (0 : ℝ) ≤ (Q : ℝ) - R := by
    have : (R : ℝ) < Q := by exact_mod_cast hRQ
    linarith
  have h1 : ((Q : ℝ) - R) * ((q : ℝ) - 2 * 2 ^ n₀) ≤ ((Q : ℝ) - R) * ((q - 2 * 2 ^ n₀ : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left hsub hQR
  have hν : (0 : ℝ) ≤ 2 ^ n₀ := by positivity
  have h2 : (2 : ℝ) ^ n₀ * (MM.T.A.mass * Q - L - 1) ≤ 2 ^ n₀ * (R : ℝ) := mul_le_mul_of_nonneg_left hRge hν
  nlinarith

/-- **the rank identifications of the source** at one order `Q` (generic in the coefficients): the rank of `Γ` of
the grid pencil over `ℂ(T)` is at least `b_D ν` (paper Lemma gridgeneric), and at every run root the scalar part keeps
its rank and the quadratic coefficient of the simultaneous test has rank at most `g ν` ((O2) with B2.8) -/
def RankHyps (MM : MatchedMinimum m₁ m₂ m₃) (L : ℕ) {n₀ : ℕ} (lj : Fin n₀ → Fin 3) : Prop :=
  Generically fun c : SecVar Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) n₀ → ℂ =>
    (∀ D : Claim4.Adapted (MM.T.secBase Q n₀ (baseIn Q _ (digits MM Q) c))
        (MM.T.secDir Q n₀ lj (dirIn Q _ (digits MM Q) lj c)), MM.T.bGen * 2 ^ n₀ ≤ D.Γ.rank) ∧
    (∀ s ∈ Srun Q (⌊MM.T.A.mass * Q⌋₊ - L),
      (MM.T.secBase Q n₀ (baseIn Q _ (digits MM Q) c)).rank ≤
        ((MM.T.N1 Q (Grid.ell Q s) n₀ (baseIn Q _ (digits MM Q) c)).map (eval (Grid.ell Q s))).rank) ∧
    (∀ s ∈ Srun Q (⌊MM.T.A.mass * Q⌋₊ - L), ∀ (m : ℕ) (b : Fin m → Idx m₁ m₂ m₃ × Aux n₀)
      (hb : Function.Injective b),
      (((MM.T.N1 Q (Grid.ell Q s) n₀ (baseIn Q _ (digits MM Q) c)).submatrix b b).map (eval (Grid.ell Q s))).det ≠ 0 →
        gamRoot Q MM.T (Grid.ell Q s) lj (baseIn Q _ (digits MM Q) c) (dirIn Q _ (digits MM Q) lj c) b hb ≤
          MM.T.gGen * 2 ^ n₀)

/-- **`six` from the rank identifications** (the inequality of `Claim4Grid.six`) -/
theorem six_of_ranks (MM : MatchedMinimum m₁ m₂ m₃) (L : ℕ) (n₀ : ℕ) (lj : Fin n₀ → Fin 3)
    (ok : MM.T.GridOK Q) (hR : RankHyps Q MM L lj) :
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
    obtain ⟨m, b, hb, hdet, hdvd⟩ := minorP_dvd_run_extra Q MM ok R lj x (baseIn_mem Q MM R c) y
      (dirIn_mem Q MM R lj c) D s hs (hcr s hs)
    exact (pow_dvd_pow _ (by have := hgam s hs m b hb hdet; omega)).trans (hdvd I J))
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

end Circle
