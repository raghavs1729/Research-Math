import P.Bridge.HalfB.PopF

/-!
# Block `HalfB`: Lemma w8b-groups (separation when `W → ∞`) and the separation bound

w8b-s4.tex, Lemmas w8b-groups and w8b-clusters (first part). With a populated window
`H' = H_X ∩ [1, G]` (`|H'| ≥ W/a`, Lemma w8b-populated) for a side `X ≠ Y`:
* `sep_pop_fin`: for every point `t` of a separated set `T` in the middle window, going down from `t` a
  point `v_t` of `Y` with no `v_t − h ∈ Y` (`h ∈ H'`) must occur within `R = (2G + 1)M` (else step (4)
  puts `M |H'| − d_X` points of `Y` above `p/4`); the windows `v_t − H'` are disjoint sets of slack
  positions, so `|T| |H'| ≤ d_X`. This replaces the two counts of the paper's proof (group starts and
  group extents) by one.
* `populated_seq`: Lemma w8b-populated along `Uf` (from `populated_fin`).
* `sep_of`: `SepStmt` for every input sequence (`W` bounded: `sep_bounded`; `W → ∞`: the above).
-/

open Finset Filter
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity HalfAI

namespace Config

variable {p : ℕ} {K : Config p}

/-- **The separation bound from a populated window**, at one index. -/
theorem sep_pop_fin {n G : ℤ} {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z) (hG : 1 ≤ G)
    (M : ℕ) (T : Finset ℤ) (hTS : T ⊆ K.S Y)
    (hcount : ((K.S Y \ Icc 0 ((p : ℤ) / 4)).card : ℤ) < (M : ℤ) * (K.Hw n G X).card - K.d n X)
    (hT : ∀ t ∈ T, t ≤ K.L Y - n - 1 ∧ n + 1 - K.m Y ≤ t - (2 * G + 1) * M - 2 * G ∧
      (p : ℤ) < 4 * (t - (2 * G + 1) * M - 2 * G))
    (hsep : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → (2 * G + 1) * M + G < |t - t'|) :
    (T.card : ℤ) * (K.Hw n G X).card ≤ K.d n X := by
  classical
  -- a point without predecessor below each `t`
  have hv : ∀ t ∈ T, ∃ v ∈ K.S Y, t - (2 * G + 1) * M ≤ v ∧ v ≤ t ∧
      ∀ h ∈ K.Hw n G X, v - h ∉ K.S Y := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hT t ht
    by_contra hno
    push Not at hno
    have := K.step4 hXY hYZ hXZ hG (hTS ht) h1 M (fun v hv hv1 hv2 => by
      obtain ⟨h, hh, hS⟩ := hno v hv hv1 hv2; exact ⟨h, hh, hS⟩) h2 h3
    linarith
  choose! v hvS hv1 hv2 hv3 using hv
  -- the windows `v_t − H'` are slack positions, pairwise disjoint
  have hmap : (T ×ˢ K.Hw n G X).card ≤ (K.Dset n Y Z).card := by
    apply card_le_card_of_injOn (fun th => K.L Y - (v th.1 - th.2))
    · intro th hth
      obtain ⟨ht, hh⟩ := mem_product.1 (mem_coe.1 hth)
      obtain ⟨h1, h2, h3⟩ := Hw_mem hh
      obtain ⟨t1, t2, t3⟩ := hT th.1 ht
      have hvS' := hvS th.1 ht
      exact mem_coe.2 (slack_pos hXY hYZ hXZ hvS' (by linarith [hv2 th.1 ht]) h1 h3
        (by linarith [hv1 th.1 ht]) (hv3 th.1 ht th.2 hh))
    · intro a ha b hb e
      obtain ⟨hta, hha⟩ := mem_product.1 (mem_coe.1 ha)
      obtain ⟨htb, hhb⟩ := mem_product.1 (mem_coe.1 hb)
      have e' : v a.1 - a.2 = v b.1 - b.2 := by simp only at e; linarith
      obtain ⟨a1, a2, -⟩ := Hw_mem hha; obtain ⟨b1, b2, -⟩ := Hw_mem hhb
      have hab : a.1 = b.1 := by
        by_contra hne
        have := hsep a.1 hta b.1 htb hne
        have := hv1 a.1 hta; have := hv2 a.1 hta; have := hv1 b.1 htb; have := hv2 b.1 htb
        rcases le_total a.1 b.1 with hle | hle
        · rw [abs_of_nonpos (by linarith)] at *; linarith
        · rw [abs_of_nonneg (by linarith)] at *; linarith
      have : a.2 = b.2 := by rw [hab] at e'; linarith
      exact Prod.ext hab this
  rw [card_product, ← K.card_D n hXY hYZ hXZ] at *
  exact_mod_cast hmap

set_option maxHeartbeats 2000000 in
/-- The separation bound from a populated window, at one index, with explicit constants. -/
theorem sep_pop_index {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z) (a a0 : ℕ)
    (ha : 1 ≤ a) (ha0 : 1 ≤ a0) (hW1 : 1 ≤ K.W)
    (hpop : K.W ≤ a * ((K.Hw (a * K.W) (a * K.W) X).card : ℤ)) (hwin : K.Window (a * K.W))
    (hmY : -3 * K.W ≤ K.m Y) (hLY : 8 * a0 * (p - 2 * K.L Y) ≤ p)
    (hpW : 1000 * a0 * (a * a * (a * a)) * K.W ≤ p)
    (hq : 48 * a0 * (a * a * a) * ((K.S Y \ Icc 0 ((p : ℤ) / 4)).card : ℤ) ≤ p)
    (T : Finset ℤ) (hTS : T ⊆ K.S Y) (hTm : ∀ t ∈ T, Out.Mid p a0 t)
    (hTsep : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → (p : ℤ) < a0 * |t - t'|) :
    (T.card : ℤ) ≤ a * (2 * a + 3) := by
  set W := K.W with hW
  set G : ℤ := a * W with hG
  set Hc : ℤ := ((K.Hw G G X).card : ℤ) with hHc
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have ha0' : (1 : ℤ) ≤ a0 := by exact_mod_cast ha0
  have hp0 : (0 : ℤ) ≤ p := by positivity
  have hG1 : 1 ≤ G := by rw [hG]; nlinarith
  have hGW : G ≤ a * a * W := by rw [hG]; nlinarith
  -- the number of windows `M`
  set D : ℤ := 4 * a0 * (2 * G + 1) with hD
  have hD0 : 0 < D := by positivity
  set Q : ℤ := (p : ℤ) / D with hQ
  have hQ1 : Q * D ≤ p := Int.ediv_mul_le _ hD0.ne'
  have hQ2 : (p : ℤ) < (Q + 1) * D := by
    have e1 := Int.emod_lt_of_pos (p : ℤ) hD0
    have e2 := Int.emod_add_mul_ediv (p : ℤ) D
    linarith
  have hD3 : D ≤ 12 * a0 * (a * a) * W := by rw [hD]; nlinarith
  have hQ3 : 2 ≤ Q := by
    by_contra hc; push Not at hc
    have : (Q + 1) * D ≤ 2 * D := mul_le_mul_of_nonneg_right (by omega) hD0.le
    nlinarith
  set M : ℕ := (Q - 1).toNat with hM
  have hM' : (M : ℤ) = Q - 1 := Int.toNat_of_nonneg (by omega)
  have hR : 4 * a0 * ((2 * G + 1) * (M : ℤ)) ≤ p := by
    rw [hM']; have : 4 * a0 * ((2 * G + 1) * (Q - 1)) = Q * D - D := by rw [hD]; ring
    linarith
  -- `d_X ≤ (2a + 1) W + 2`
  have hd := K.d_le hwin (by positivity) X
  rw [← hW] at hd
  have hd0 := d_nonneg (K := K) G X
  -- the count of step (4) exceeds the convergence bound
  have hcount : ((K.S Y \ Icc 0 ((p : ℤ) / 4)).card : ℤ) < (M : ℤ) * Hc - K.d G X := by
    have e1 : (M : ℤ) * W ≤ a * ((M : ℤ) * Hc) := by
      have := mul_le_mul_of_nonneg_left hpop (show (0 : ℤ) ≤ M by positivity); linarith
    -- `M W ≥ p/(48 a0 a²)` roughly: `(M + 2) D > p`
    have e2 : (p : ℤ) < ((M : ℤ) + 2) * D := by rw [hM']; linarith
    have e3 : ((M : ℤ) + 2) * D ≤ ((M : ℤ) + 2) * (12 * a0 * (a * a) * W) :=
      mul_le_mul_of_nonneg_left hD3 (by positivity)
    have e4 : (a : ℤ) * (K.d G X) ≤ a * ((2 * a + 1) * W + 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    by_contra hc; push Not at hc
    set qc : ℤ := ((K.S Y \ Icc 0 ((p : ℤ) / 4)).card : ℤ) with hqc
    set d := K.d G X with hdd
    have hqc0 : 0 ≤ qc := by positivity
    have hA : (0 : ℤ) ≤ 12 * a0 * (a * a) := by positivity
    have L2 : 12 * a0 * (a * a) * ((M : ℤ) * W) ≤ 12 * a0 * (a * a) * (a * ((M : ℤ) * Hc)) :=
      mul_le_mul_of_nonneg_left e1 hA
    have L3 : (a : ℤ) * ((M : ℤ) * Hc) ≤ a * (qc + d) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have L3' : 12 * a0 * (a * a) * (a * ((M : ℤ) * Hc)) ≤ 12 * a0 * (a * a) * (a * (qc + d)) :=
      mul_le_mul_of_nonneg_left L3 hA
    have L5 : 12 * a0 * (a * a) * (a * d) ≤ 12 * a0 * (a * a) * (a * ((2 * a + 1) * W + 2)) :=
      mul_le_mul_of_nonneg_left e4 hA
    have L6 : (a : ℤ) * ((2 * a + 1) * W + 2) ≤ 5 * (a * a * W) := by
      have h1 : (a : ℤ) * W ≤ a * a * W := by
        have := mul_le_mul_of_nonneg_right (show (a : ℤ) ≤ a * a by nlinarith) (show (0 : ℤ) ≤ W by linarith)
        linarith
      have h2 : (a : ℤ) ≤ a * a * W := by
        have h3 : (a : ℤ) ≤ a * a := by nlinarith
        have := mul_le_mul_of_nonneg_left hW1 (show (0 : ℤ) ≤ a * a by positivity)
        linarith
      linarith
    have L6' : 12 * a0 * (a * a) * (a * ((2 * a + 1) * W + 2)) ≤ 12 * a0 * (a * a) * (5 * (a * a * W)) :=
      mul_le_mul_of_nonneg_left L6 hA
    have L7 : (1000 : ℤ) * a0 * (a * a) * W ≤ p := by
      have : (1000 : ℤ) * a0 * (a * a) * W ≤ 1000 * a0 * (a * a * (a * a)) * W := by
        have h1 : (a * a : ℤ) ≤ a * a * (a * a) := le_mul_of_one_le_right (by positivity) (by nlinarith)
        have := mul_le_mul_of_nonneg_left h1 (show (0 : ℤ) ≤ 1000 * a0 by positivity)
        have := mul_le_mul_of_nonneg_right this (show (0 : ℤ) ≤ W by linarith)
        linarith
      linarith
    linarith
  have ha4 : (a : ℤ) ≤ a * a * (a * a) := by
    have h1 : (1 : ℤ) ≤ a * a * a := by nlinarith
    nlinarith
  have hsm1 : 1000 * (a0 * G) ≤ p := by
    have : (a0 : ℤ) * G ≤ a0 * (a * a * (a * a)) * W := by
      rw [hG]
      have := mul_le_mul_of_nonneg_right ha4 (show (0 : ℤ) ≤ W by linarith)
      have := mul_le_mul_of_nonneg_left this (show (0 : ℤ) ≤ a0 by positivity)
      linarith
    linarith
  have hsm2 : 1000 * (a0 * W) ≤ p := by
    have : (a0 : ℤ) * W ≤ a0 * G := by
      rw [hG]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith
  have hsm3 : 1000 * (a0 : ℤ) ≤ p := by
    have : (a0 : ℤ) ≤ a0 * W := le_mul_of_one_le_right (by positivity) hW1
    linarith
  have hT : ∀ t ∈ T, t ≤ K.L Y - G - 1 ∧ G + 1 - K.m Y ≤ t - (2 * G + 1) * M - 2 * G ∧
      (p : ℤ) < 4 * (t - (2 * G + 1) * M - 2 * G) := by
    intro t ht
    obtain ⟨t1, t2⟩ := hTm t ht
    refine ⟨?_, ?_, ?_⟩
    · have key : (a0 : ℤ) * 0 ≤ a0 * (2 * (K.L Y - G - 1) - 2 * t) := by linarith
      have := le_of_mul_le_mul_left key (by positivity : (0 : ℤ) < a0)
      linarith
    · have key : (a0 : ℤ) * (4 * (G + 1 - K.m Y)) ≤ a0 * (4 * (t - (2 * G + 1) * M - 2 * G)) := by
        have : (a0 : ℤ) * (4 * (G + 1 - K.m Y)) ≤ a0 * (4 * (G + 1 + 3 * W)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have := le_of_mul_le_mul_left key (by positivity : (0 : ℤ) < a0)
      linarith
    · have key : (a0 : ℤ) * p < a0 * (4 * (t - (2 * G + 1) * M - 2 * G)) := by linarith
      exact lt_of_mul_lt_mul_left key (by positivity)
  have hsep : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → (2 * G + 1) * M + G < |t - t'| := by
    intro t ht t' ht' hne
    have := hTsep t ht t' ht' hne
    have key : (a0 : ℤ) * ((2 * G + 1) * M + G) < a0 * |t - t'| := by linarith
    exact lt_of_mul_lt_mul_left key (by positivity)
  have hmain := K.sep_pop_fin hXY hYZ hXZ hG1 M T hTS hcount hT hsep
  have : (T.card : ℤ) * W ≤ a * ((T.card : ℤ) * Hc) := by
    have := mul_le_mul_of_nonneg_left hpop (show (0 : ℤ) ≤ T.card by positivity); linarith
  have : (a : ℤ) * ((T.card : ℤ) * Hc) ≤ a * ((2 * a + 1) * W + 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  nlinarith

end Config

end BridgePlan.HalfB

namespace BridgePlan.HalfB

open LowDensity HalfAI Filter Finset

namespace Config

variable {p : ℕ} {K : Config p}

theorem Hw_mono {n n' : ℤ} (hnn : n ≤ n') (X : Fin 3) : K.Hw n n X ⊆ K.Hw n' n' X := by
  intro v hv
  obtain ⟨hH, h1, h2⟩ := mem_filter.1 hv
  exact mem_filter.2 ⟨K.H_mono hnn X hH, h1, by linarith⟩

theorem h_le_Hw' {n : ℤ} (X : Fin 3) : K.h n X ≤ 1 + (K.Hw n n X).card := by
  classical
  have hcov : K.H n X ⊆ {0} ∪ K.Hw n n X := by
    intro v hv
    rcases eq_or_lt_of_le (H_nonneg hv) with h | h
    · simp [← h]
    · exact mem_union_right _ (mem_filter.2 ⟨hv, by omega, (K.mem_H.1 hv).2⟩)
  have := (card_le_card hcov).trans (card_union_le _ _)
  simp only [card_singleton] at this
  unfold h; exact_mod_cast this

end Config

/-- The convergence to `[0, 1/4]`, second half, with integers. -/
theorem quarter_int2 {F : FailSeq} {c : (n : ℕ) → LiftCfg (F.p n)} (hQL : QuarterLimit F c) (K : ℕ)
    (hK : 1 ≤ K) : ∀ᶠ n in Uf, ∀ i, (K : ℤ) * ((Icc 0 ((F.p n : ℤ) / 4) \ (c n).S i).card : ℕ) ≤ F.p n := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  filter_upwards [hQL (1 / K) (by positivity)] with n hn i
  have h := hn i
  push_cast at h
  have h2 : (((Icc 0 ((F.p n : ℤ) / 4) \ (c n).S i).card : ℕ) : ℝ) ≤ 1 / K * F.p n := by
    have : (0 : ℝ) ≤ (((c n).S i \ Icc 0 ((F.p n : ℤ) / 4)).card : ℕ) := by positivity
    push_cast at this ⊢; linarith
  have h3 : (K : ℝ) * (((Icc 0 ((F.p n : ℤ) / 4) \ (c n).S i).card : ℕ) : ℝ) ≤ F.p n := by
    have := mul_le_mul_of_nonneg_left h2 hK0.le
    rw [← mul_assoc, mul_one_div_cancel hK0.ne', one_mul] at this
    exact this
  exact_mod_cast h3

/-- An eventual existential over `Fin 3` along `Uf` picks one value. -/
theorem eventually_exists_fin3 {P : ℕ → Fin 3 → Prop} (h : ∀ᶠ n in Uf, ∃ Y, P n Y) :
    ∃ Y, ∀ᶠ n in Uf, P n Y := by
  have h' : ∀ᶠ n in Uf, P n 0 ∨ (P n 1 ∨ P n 2) := by
    filter_upwards [h] with n ⟨Y, hY⟩
    fin_cases Y
    · exact Or.inl hY
    · exact Or.inr (Or.inl hY)
    · exact Or.inr (Or.inr hY)
  rcases Ultrafilter.eventually_or.1 h' with h0 | h12
  · exact ⟨0, h0⟩
  rcases Ultrafilter.eventually_or.1 h12 with h1 | h2
  · exact ⟨1, h1⟩
  · exact ⟨2, h2⟩

/-- **Lemma w8b-populated** along `Uf`. -/
theorem populated_seq [PlanHyps] (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hQ : QInput F c)
    (hWinf : ∀ M : ℕ, ∀ᶠ n in Uf, (M : ℤ) ≤ (c n).W) :
    ∃ a : ℕ, 1 ≤ a ∧ ∀ᶠ n in Uf, ∀ Y : Fin 3, ∃ X, X ≠ Y ∧
      (c n).W ≤ a * (((c n).toConfig.Hw (a * (c n).W) (a * (c n).W) X).card : ℤ) := by
  classical
  by_contra hno
  push Not at hno
  -- `Sm a n X`: `a |H_X ∩ [1, aW]| < W`
  have mono : ∀ a a' : ℕ, a ≤ a' → ∀ n X,
      (a' : ℤ) * (((c n).toConfig.Hw (a' * (c n).W) (a' * (c n).W) X).card : ℤ) < (c n).W →
      (a : ℤ) * (((c n).toConfig.Hw (a * (c n).W) (a * (c n).W) X).card : ℤ) < (c n).W := by
    intro a a' haa n X h
    have hW0 : 0 ≤ (c n).W := le_of_lt (LiftCfg.W_toConfig (c n) ▸ (c n).toConfig.W_pos)
    have haa' : (a : ℤ) ≤ a' := by exact_mod_cast haa
    have hsub := (c n).toConfig.Hw_mono (show (a : ℤ) * (c n).W ≤ a' * (c n).W from
      mul_le_mul_of_nonneg_right haa' hW0) X
    have hc : (((c n).toConfig.Hw (a * (c n).W) (a * (c n).W) X).card : ℤ) ≤
        (((c n).toConfig.Hw (a' * (c n).W) (a' * (c n).W) X).card : ℤ) := by
      exact_mod_cast card_le_card hsub
    have : (a : ℤ) * (((c n).toConfig.Hw (a * (c n).W) (a * (c n).W) X).card : ℤ) ≤
        (a' : ℤ) * (((c n).toConfig.Hw (a' * (c n).W) (a' * (c n).W) X).card : ℤ) :=
      mul_le_mul haa' hc (by positivity) (by positivity)
    linarith
  have h1 : ∀ a : ℕ, 1 ≤ a → ∀ᶠ n in Uf, ∃ Y : Fin 3, ∀ X, X ≠ Y →
      (a : ℤ) * (((c n).toConfig.Hw (a * (c n).W) (a * (c n).W) X).card : ℤ) < (c n).W := by
    intro a ha
    exact hno a ha
  -- one side `X0` whose two partners are small at every scale
  have hY : ∃ X0 : Fin 3, ∀ a : ℕ, 1 ≤ a → ∀ᶠ n in Uf, ∀ X, X ≠ X0 →
      (a : ℤ) * (((c n).toConfig.Hw (a * (c n).W) (a * (c n).W) X).card : ℤ) < (c n).W := by
    by_contra hno2
    push Not at hno2
    choose aY haY hnot using hno2
    set A := aY 0 + aY 1 + aY 2 + 1
    obtain ⟨Y, hYev⟩ := eventually_exists_fin3 (h1 A (by omega))
    have hle : aY Y ≤ A := by
      have : Y = 0 ∨ Y = 1 ∨ Y = 2 := by fin_cases Y <;> simp
      rcases this with rfl | rfl | rfl <;> simp only [A] <;> omega
    have hA : ∀ᶠ n in Uf, ∀ X, X ≠ Y →
        ((aY Y : ℕ) : ℤ) * (((c n).toConfig.Hw (aY Y * (c n).W) (aY Y * (c n).W) X).card : ℤ) < (c n).W := by
      filter_upwards [hYev] with n hn X hX
      exact mono _ _ hle n X (hn X hX)
    obtain ⟨n, ⟨X, hX, hle'⟩, hlt⟩ := ((hnot Y).and hA).exists
    exact absurd (hlt X hX) (not_lt.2 hle')
  obtain ⟨X0, hX0⟩ := hY
  -- the constants
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, (κ : ℤ) = 2 ^ (10 ^ 12) := ⟨2 ^ (10 ^ 12), by rw [Nat.cast_pow, Nat.cast_ofNat]⟩
  have hκq : ∀ {a b : ℤ}, a ≤ 2 ^ (10 ^ 12) * b → a ≤ κ * b := fun h => by rw [hκ]; exact h
  clear hκ
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, 2 * (κ + 2) ≤ 2 ^ J := ⟨2 * (κ + 2), (Nat.lt_two_pow_self).le⟩
  set A' : ℕ := 1280000 * (κ + 2) * 4 ^ J with hA'
  have hA'1 : 1 ≤ A' := by have : 0 < A' := by rw [hA']; positivity
                           omega
  obtain ⟨n, hsm, hWA, ⟨hWs, hLs, _⟩, hq4, hq2, hl, hr, ⟨_, hqE⟩⟩ :=
    ((hX0 A' hA'1).and ((hWinf A').and ((eventually_small F c hQ.1 (1000000 * (κ + 2)) (by omega)).and
      ((quarter_int hQ.2.2 (10000 * (κ + 2)) (by omega)).and ((quarter_int2 hQ.2.2 10 (by omega)).and
      (hQ.1.lift.and ((eventually_r_ge F 10).and hQ.2.1))))))).exists
  letI := F.fact n
  set cc := c n
  have hW1 : 1 ≤ cc.W := LiftCfg.W_toConfig cc ▸ cc.toConfig.W_pos
  set ζ := max (cc.toConfig.h (64 * cc.W) (j3 X0)) (cc.toConfig.h (64 * cc.W) (k3 X0)) with hζ
  have hζV : ∀ V, V ≠ X0 → (A' : ℤ) * cc.toConfig.h (64 * cc.W) V < 2 * cc.W := by
    intro V hV
    have h1 := cc.toConfig.h_le_Hw' (n := 64 * cc.W) V
    have h64 : (64 : ℤ) * cc.W ≤ A' * cc.W := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      rw [hA']; push_cast; nlinarith [pow_pos (show (0 : ℤ) < 4 by norm_num) J]
    have h2 : ((cc.toConfig.Hw (64 * cc.W) (64 * cc.W) V).card : ℤ) ≤
        ((cc.toConfig.Hw (A' * cc.W) (A' * cc.W) V).card : ℤ) := by
      exact_mod_cast card_le_card (cc.toConfig.Hw_mono h64 V)
    have h3 := hsm V hV
    have : (A' : ℤ) * cc.toConfig.h (64 * cc.W) V ≤ A' * (1 + ((cc.toConfig.Hw (A' * cc.W) (A' * cc.W) V).card : ℤ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hXY : j3 X0 ≠ X0 := by fin_cases X0 <;> decide
  have hXZ : k3 X0 ≠ X0 := by fin_cases X0 <;> decide
  have hζ0 : 0 ≤ ζ := le_trans (by unfold Config.h; positivity) (le_max_left _ _)
  have hAζ : (A' : ℤ) * ζ < 2 * cc.W := by
    rcases max_choice (cc.toConfig.h (64 * cc.W) (j3 X0)) (cc.toConfig.h (64 * cc.W) (k3 X0)) with h | h
    · rw [hζ, h]; exact hζV _ hXY
    · rw [hζ, h]; exact hζV _ hXZ
  have hκ0 : (0 : ℤ) ≤ κ := by positivity
  have h4J : (0 : ℤ) < 4 ^ J := by positivity
  apply populated_fin (F.extremal n) hr cc hl κ J (hκq hqE) hJ X0 ζ hζ0 (le_max_left _ _)
    (le_max_right _ _) ?_ ?_ ?_ ?_ ?_
  · -- `ζ` is tiny against `W`
    have e1 : (A' : ℤ) = 1280000 * ((κ + 2) * 4 ^ J) := by rw [hA']; push_cast; ring
    rw [e1] at hAζ hWA
    have : 10000 * ((κ + 2 : ℤ) * 4 ^ J) * (ζ + 1) * 128 ≤ 2 * cc.W + cc.W := by nlinarith
    nlinarith
  · have : ((1000000 * (κ + 2) : ℕ) : ℤ) = 1000000 * (κ + 2) := by push_cast; ring
    rw [this] at hWs; exact hWs
  · intro i
    have := hLs i
    have : (1000 : ℤ) * |2 * cc.L i - F.p n| ≤ ((1000000 * (κ + 2) : ℕ) : ℤ) * |2 * cc.L i - F.p n| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _); push_cast; nlinarith
    linarith
  · intro i; have := hq4 i; push_cast at this ⊢; linarith
  · intro i; have := hq2 i; push_cast at this ⊢; linarith

/-- **The separation bound when `W → ∞`.** -/
theorem sep_infty [PlanHyps] (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hQ : QInput F c)
    (hWinf : ∀ M : ℕ, ∀ᶠ n in Uf, (M : ℤ) ≤ (c n).W) : Out.SepStmt F c := by
  classical
  obtain ⟨a0', ha0', hpop⟩ := populated_seq F c hQ hWinf
  set a := a0' + 3 with ha
  refine ⟨a * (2 * a + 3), fun a0 ha0 => ?_⟩
  filter_upwards [hpop, hQ.1.lift, eventually_small F c hQ.1 (8000 * a0 * (a * a * (a * a)))
      (by apply Nat.one_le_iff_ne_zero.2; simp only [ne_eq, mul_eq_zero, not_or]; omega),
    quarter_int hQ.2.2 (48 * a0 * (a * a * a))
      (by apply Nat.one_le_iff_ne_zero.2; simp only [ne_eq, mul_eq_zero, not_or]; omega)] with n hn hl ⟨hWs, hLs, hqs⟩ hq4 i T hTS hTm hTsep
  letI := F.fact n
  set cc := c n
  set K := cc.toConfig
  have hKW : K.W = cc.W := LiftCfg.W_toConfig cc
  have hW1 : 1 ≤ K.W := K.W_pos
  obtain ⟨X, hXi, hX⟩ := hn i
  obtain ⟨Z, hZX, hZi⟩ := Config.third3 X i
  -- the populated window at the scale `a`
  have hpop' : K.W ≤ a * ((K.Hw (a * K.W) (a * K.W) X).card : ℤ) := by
    rw [hKW]
    have haa : (a0' : ℤ) ≤ a := by rw [ha]; push_cast; omega
    have hsub := K.Hw_mono (show (a0' : ℤ) * cc.W ≤ a * cc.W from
      mul_le_mul_of_nonneg_right haa (by rw [← hKW]; omega)) X
    have hc : ((K.Hw (a0' * cc.W) (a0' * cc.W) X).card : ℤ) ≤ ((K.Hw (a * cc.W) (a * cc.W) X).card : ℤ) := by
      exact_mod_cast card_le_card hsub
    have : (a0' : ℤ) * ((K.Hw (a0' * cc.W) (a0' * cc.W) X).card : ℤ) ≤ a * ((K.Hw (a * cc.W) (a * cc.W) X).card : ℤ) :=
      mul_le_mul haa hc (by positivity) (by positivity)
    linarith
  -- window and size facts
  have hD0 : ∀ j, 0 ≤ K.D j := D_nonneg (F.extremal n) cc hl
  have hDW : ∀ j, K.D j ≤ 2 * K.W - 2 - 2 * |cc.q| := D_le_W (F.extremal n) cc hl
  have hqW : |cc.q| ≤ K.W - 1 := by
    have e : K.W = 1 + |K.q| + max |K.E 0| (max |K.E 1| |K.E 2|) := rfl
    have e2 : |K.q| = |cc.q| := rfl
    have : 0 ≤ max |K.E 0| (max |K.E 1| |K.E 2|) := le_trans (abs_nonneg _) (le_max_left _ _)
    linarith
  have hq1 := le_abs_self cc.q; have hq2 := neg_abs_le cc.q
  have hm : ∀ j, K.m j = K.D j - cc.q := fun j => rfl
  have hMbig : (8000 : ℤ) * a0 * (a * a * (a * a)) ≥ 8000 := by
    have : (1 : ℤ) ≤ a0 := by exact_mod_cast ha0
    have : (1 : ℤ) ≤ a * a * (a * a) := by
      have h1 : (1 : ℤ) ≤ a := by rw [ha]; push_cast; omega
      have h2 := one_le_mul_of_one_le_of_one_le h1 h1
      exact one_le_mul_of_one_le_of_one_le h2 h2
    nlinarith
  set K' : ℤ := ((8000 * a0 * (a * a * (a * a)) : ℕ) : ℤ) with hK'
  have hK'e : K' = 8000 * a0 * (a * a * (a * a)) := by rw [hK']; push_cast; ring
  have hLlo : ∀ j, K' * (F.p n - 2 * cc.L j) ≤ F.p n := fun j =>
    le_trans (mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact le_abs_self _) (by positivity))
      (hLs j)
  have hWs' : K' * K.W ≤ F.p n := by rw [hKW]; exact hWs
  have ha3 : (3 : ℤ) ≤ a := by rw [ha]; push_cast; omega
  have ha4 : (a : ℤ) ≤ a * a * (a * a) := by
    have h1 : (1 : ℤ) ≤ a := by omega
    have h2 : (1 : ℤ) ≤ a * (a * a) :=
      one_le_mul_of_one_le_of_one_le h1 (one_le_mul_of_one_le_of_one_le h1 h1)
    have := le_mul_of_one_le_right (show (0 : ℤ) ≤ a by omega) h2
    linarith
  have hK8a : (8000 : ℤ) * a ≤ K' := by
    have h0 : (1 : ℤ) ≤ a0 := by exact_mod_cast ha0
    have := le_mul_of_one_le_left (show (0 : ℤ) ≤ a * a * (a * a) by positivity) h0
    rw [hK'e]; linarith
  have hwin : K.Window (a * K.W) := by
    refine ⟨fun j => ?_, ?_⟩
    · rw [hm j]
      have := hDW j
      have : (3 : ℤ) * K.W ≤ a * K.W := mul_le_mul_of_nonneg_right ha3 (by omega)
      linarith
    · have hQs : K.Qs = cc.L 0 + cc.L 1 + cc.L 2 - F.p n - cc.q := rfl
      have hu : 8000 * (a * K.W) ≤ F.p n := by
        have := mul_le_mul_of_nonneg_right hK8a (show (0 : ℤ) ≤ K.W by omega)
        linarith
      have hWu : K.W ≤ a * K.W := le_mul_of_one_le_left (by omega) (by omega)
      have hLj : ∀ j, 8000 * ((F.p n : ℤ) - 2 * cc.L j) ≤ F.p n := fun j => by
        rcases le_total 0 ((F.p n : ℤ) - 2 * cc.L j) with h0 | h0
        · have := mul_le_mul_of_nonneg_right (show (8000 : ℤ) ≤ K' by linarith) h0
          linarith [hLlo j]
        · have : (0 : ℤ) ≤ F.p n := by positivity
          linarith
      have := hLj 0; have := hLj 1; have := hLj 2
      linarith
  have hmY : -3 * K.W ≤ K.m i := by rw [hm i, hKW]; linarith [hD0 i]
  have hLY : 8 * a0 * (F.p n - 2 * K.L i) ≤ F.p n := by
    rcases le_total 0 ((F.p n : ℤ) - 2 * cc.L i) with h0 | h0
    · have : (8 : ℤ) * a0 ≤ K' := by
        rw [hK'e]
        have : (1 : ℤ) ≤ a * a * (a * a) := by nlinarith
        nlinarith
      have := mul_le_mul_of_nonneg_right this h0
      have := hLlo i
      show (8 : ℤ) * a0 * (F.p n - 2 * cc.L i) ≤ F.p n
      linarith
    · have : (8 : ℤ) * a0 * (F.p n - 2 * cc.L i) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
      show (8 : ℤ) * a0 * (F.p n - 2 * cc.L i) ≤ F.p n
      linarith [show (0 : ℤ) ≤ F.p n by positivity]
  have hpW : 1000 * a0 * (a * a * (a * a)) * K.W ≤ F.p n := by
    have : (1000 : ℤ) * a0 * (a * a * (a * a)) * K.W ≤ K' * K.W := by
      rw [hK'e]; apply mul_le_mul_of_nonneg_right _ (by omega); nlinarith
    linarith
  have hq : 48 * a0 * (a * a * a) * ((K.S i \ Icc 0 ((F.p n : ℤ) / 4)).card : ℤ) ≤ F.p n := by
    have := hq4 i; push_cast at this; exact this
  have := K.sep_pop_index hXi hZi.symm hZX.symm a a0 (by omega) ha0 hW1 hpop' hwin hmY hLY hpW hq
    T hTS hTm hTsep
  have e : ((a * (2 * a + 3) : ℕ) : ℤ) = a * (2 * a + 3) := by push_cast; ring
  exact_mod_cast (show (T.card : ℤ) ≤ ((a * (2 * a + 3) : ℕ) : ℤ) by rw [e]; exact this)

/-- **The separation bound**, for every input sequence (Lemmas w8b-groups and w8b-boundedW). -/
theorem sep_of [PlanHyps] (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hQ : QInput F c) :
    Out.SepStmt F c := by
  by_cases h : ∀ M : ℕ, ∀ᶠ n in Uf, (M : ℤ) ≤ (c n).W
  · exact sep_infty F c hQ h
  · push Not at h
    obtain ⟨M, hM⟩ := h
    exact sep_bounded F c hQ M (by filter_upwards [hM] with n hn; linarith)

end BridgePlan.HalfB
