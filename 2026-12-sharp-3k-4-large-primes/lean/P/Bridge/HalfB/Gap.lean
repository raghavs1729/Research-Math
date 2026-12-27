import P.Bridge.HalfB.QTReduce

/-!
# Block `HalfB`: Lemma w8b-clusters in gap form

w8b-s4.tex, proof of Lemma w8b-clusters. The paper takes Hausdorff limits of the sets `Ω_X(p)`; along the
ultrafilter `Uf` the following equivalent bookkeeping suffices. `Mid p a x`: `x ∈ [p/4 + p/a, p/2 − p/a]`.

* `SepStmt`: (Lemmas w8b-groups / w8b-boundedW) a bound `B` such that for every `a`, eventually no side has
  more than `B` points in the middle window `Mid · a` that are pairwise more than `p/a` apart.
* `GapStmt`: there is a fixed `m` such that for every `K`, eventually every point `x` of every side is a
  core point (`K(4x − p) ≤ p`), a high point (`K(L − x) ≤ p`), or lies in `Mid · m`.
* `gap_of_sep`: `SepStmt → GapStmt` (if the gap failed for every `m`, one would find, by induction,
  `j` points pairwise separated in a middle window for every `j`: points close to `p/4` or `p/2` at ever
  smaller scales).
* `scale_of_gap`: a diagonal scale `w = o(p)` with `|2L − p|, |q| ≤ w`, `√(pW) ≤ w`, and eventually every
  point is `≤ p/4 + w/4`, within `w` of `L`, or in `Mid · m` (the outliers).
-/

open Finset Filter
open scoped Pointwise

namespace BridgePlan.HalfB

open HalfAI LowDensity

namespace Out

theorem eventually_ge_atTop_of_hyper (M : ℕ) : ∀ᶠ n in Uf, M ≤ n :=
  (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite) (eventually_ge_atTop M)

/-- `x` lies in the middle window `[p/4 + p/a, p/2 − p/a]`. -/
def Mid (p : ℕ) (a : ℕ) (x : ℤ) : Prop :=
  4 * (p : ℤ) ≤ a * (4 * x - p) ∧ 2 * (p : ℤ) ≤ a * (p - 2 * x)

/-- Separation bound (Lemmas w8b-groups and w8b-boundedW, in the form used). -/
def SepStmt (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) : Prop :=
  ∃ B : ℕ, ∀ a : ℕ, 1 ≤ a → ∀ᶠ n in Uf, ∀ i, ∀ T ⊆ (c n).S i, (∀ t ∈ T, Mid (F.p n) a t) →
    (∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → (F.p n : ℤ) < a * |t - t'|) → T.card ≤ B

/-- The classification of the points at the scale `K`. -/
def Cls (p : ℕ) (c : LiftCfg p) (K m : ℕ) : Prop :=
  ∀ i, ∀ x ∈ c.S i, (K : ℤ) * (4 * x - p) ≤ p ∨ (K : ℤ) * (c.L i - x) ≤ p ∨ Mid p m x

/-- Lemma w8b-clusters in gap form. -/
def GapStmt (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ ∀ K : ℕ, ∀ᶠ n in Uf, Cls (F.p n) (c n) K m

theorem Mid.mono {p a a' : ℕ} {x : ℤ} (hp : 0 < p) (h : Mid p a x) (haa : a ≤ a') :
    Mid p a' x := by
  obtain ⟨h1, h2⟩ := h
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have e1 : (0 : ℤ) ≤ 4 * x - p := by
    by_contra hc; push Not at hc
    have : (a : ℤ) * (4 * x - p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc.le
    linarith
  have e2 : (0 : ℤ) ≤ p - 2 * x := by
    by_contra hc; push Not at hc
    have : (a : ℤ) * (p - 2 * x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc.le
    linarith
  have ha : (a : ℤ) ≤ a' := by exact_mod_cast haa
  exact ⟨le_trans h1 (mul_le_mul_of_nonneg_right ha e1),
    le_trans h2 (mul_le_mul_of_nonneg_right ha e2)⟩

/-- A point beyond the core and the high end at the scale `K` lies in `Mid · a'` for `a' ≥ 4K`. -/
theorem mid_of_far {p K a' : ℕ} {x L : ℤ} (hK : 1 ≤ K) (h4 : 4 * K ≤ a')
    (hx1 : (p : ℤ) < K * (4 * x - p)) (hx2 : (p : ℤ) < K * (L - x))
    (hL : (K : ℤ) * |2 * L - p| ≤ p) : Mid p a' x := by
  have hK' : (1 : ℤ) ≤ K := by exact_mod_cast hK
  have hp : (0 : ℤ) ≤ p := by positivity
  have hpos1 : 0 < 4 * x - p := by
    by_contra h; push Not at h
    have : (K : ℤ) * (4 * x - p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
    linarith
  have hL' : (K : ℤ) * (2 * L - p) ≤ p := le_trans (mul_le_mul_of_nonneg_left (le_abs_self _)
    (by linarith)) hL
  have hpx : (p : ℤ) < K * (p - 2 * x) := by nlinarith
  have hpos2 : 0 < p - 2 * x := by
    by_contra h; push Not at h
    have : (K : ℤ) * (p - 2 * x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
    linarith
  have h4K : (4 * K : ℤ) ≤ a' := by exact_mod_cast h4
  refine ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right h4K hpos1.le; nlinarith
  · have := mul_le_mul_of_nonneg_right h4K hpos2.le; nlinarith

/-- The separation bound for subsets of the union of the three sides. -/
theorem sep_union {p : ℕ} {c : LiftCfg p} {B a : ℕ}
    (hB : ∀ i, ∀ T ⊆ c.S i, (∀ t ∈ T, Mid p a t) →
      (∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → (p : ℤ) < a * |t - t'|) → T.card ≤ B)
    (T : Finset ℤ) (hT : ∀ t ∈ T, ∃ i, t ∈ c.S i) (hmid : ∀ t ∈ T, Mid p a t)
    (hsep : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → (p : ℤ) < a * |t - t'|) : T.card ≤ 3 * B := by
  classical
  have hcov : T ⊆ T.filter (· ∈ c.S 0) ∪ T.filter (· ∈ c.S 1) ∪ T.filter (· ∈ c.S 2) := by
    intro t ht
    obtain ⟨i, hi⟩ := hT t ht
    have : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases this with rfl | rfl | rfl <;> simp [ht, hi]
  have hi : ∀ i, (T.filter (· ∈ c.S i)).card ≤ B := fun i =>
    hB i _ (fun t ht => (mem_filter.1 ht).2) (fun t ht => hmid t (mem_filter.1 ht).1)
      (fun t ht t' ht' => hsep t (mem_filter.1 ht).1 t' (mem_filter.1 ht').1)
  have := (card_le_card hcov).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have := hi 0; have := hi 1; have := hi 2
  omega

/-- The induction step: a point outside the core, the high end and `Mid · (2a)` is far from
`Mid · a`, and lies in `Mid · (4K)`. -/
theorem step_arith {p a K : ℕ} {x t L : ℤ} (ha : 1 ≤ a) (hK : 1 ≤ K)
    (hx1 : (p : ℤ) < K * (4 * x - p)) (hx2 : (p : ℤ) < K * (L - x))
    (hL : (K : ℤ) * |2 * L - p| ≤ p) (hx3 : ¬ Mid p (2 * a) x) (ht : Mid p a t) :
    Mid p (max (4 * K) (2 * a)) x ∧ (p : ℤ) < (max (4 * K) (2 * a) : ℕ) * |t - x| := by
  have hK' : (1 : ℤ) ≤ K := by exact_mod_cast hK
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
  have hp : (0 : ℤ) ≤ p := by positivity
  have hpos1 : 0 < 4 * x - p := by
    by_contra h; push Not at h
    have : (K : ℤ) * (4 * x - p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
    linarith
  -- `K (p − 2x) > p`
  have hL' : (K : ℤ) * (2 * L - p) ≤ p := le_trans (mul_le_mul_of_nonneg_left (le_abs_self _)
    (by linarith)) hL
  have hpx : (p : ℤ) < K * (p - 2 * x) := by nlinarith
  have hpos2 : 0 < p - 2 * x := by
    by_contra h; push Not at h
    have : (K : ℤ) * (p - 2 * x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
    linarith
  set a' : ℕ := max (4 * K) (2 * a) with ha'def
  have h4K : (4 * K : ℤ) ≤ a' := by rw [ha'def]; push_cast; exact le_max_left _ _
  have h2a : (2 * a : ℤ) ≤ a' := by rw [ha'def]; push_cast; exact le_max_right _ _
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have := mul_le_mul_of_nonneg_right h4K hpos1.le
    nlinarith
  · have := mul_le_mul_of_nonneg_right h4K hpos2.le
    nlinarith
  · obtain ⟨t1, t2⟩ := ht
    simp only [Mid, not_and_or, not_le] at hx3
    push_cast at hx3
    rcases hx3 with h | h
    · -- `x` close to `p/4`
      have htx : (p : ℤ) < 2 * a * (t - x) := by nlinarith
      have hpos : 0 < t - x := by
        by_contra hc; push Not at hc
        have : (2 * a : ℤ) * (t - x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
        linarith
      rw [abs_of_pos hpos]
      have := mul_le_mul_of_nonneg_right h2a hpos.le
      linarith
    · have htx : (p : ℤ) < 2 * a * (x - t) := by nlinarith
      have hpos : 0 < x - t := by
        by_contra hc; push Not at hc
        have : (2 * a : ℤ) * (x - t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
        linarith
      rw [abs_of_neg (by linarith : t - x < 0)]
      have := mul_le_mul_of_nonneg_right h2a hpos.le
      linarith

/-- **Lemma w8b-clusters**, gap form. -/
theorem gap_of_sep (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hH : HalfSetting F c)
    (hS : SepStmt F c) : GapStmt F c := by
  classical
  obtain ⟨B, hB⟩ := hS
  by_contra hno
  simp only [GapStmt, not_exists, not_and] at hno
  -- for every `m ≥ 1` some scale `K ≥ 1` fails eventually
  have bad : ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, 1 ≤ K ∧ ∀ᶠ n in Uf, ∃ i, ∃ x ∈ (c n).S i,
      (F.p n : ℤ) < K * (4 * x - F.p n) ∧ (F.p n : ℤ) < K * ((c n).L i - x) ∧
        ¬ Mid (F.p n) m x := by
    intro m hm
    have := hno m hm
    push Not at this
    obtain ⟨K, hK⟩ := this
    rcases Nat.eq_zero_or_pos K with rfl | hKp
    · exfalso
      obtain ⟨n, hn⟩ := hK.exists
      exact hn (fun i x _ => Or.inl (by simp))
    refine ⟨K, hKp, ?_⟩
    filter_upwards [hK] with n hn
    simp only [Cls, not_forall, not_or, not_le] at hn
    obtain ⟨i, x, hx, h1, h2, h3⟩ := hn
    exact ⟨i, x, hx, h1, h2, h3⟩
  -- `j` separated points for every `j`
  have claim : ∀ j : ℕ, ∃ a : ℕ, 1 ≤ a ∧ ∀ᶠ n in Uf, ∃ T : Finset ℤ, T.card = j ∧
      (∀ t ∈ T, ∃ i, t ∈ (c n).S i) ∧ (∀ t ∈ T, Mid (F.p n) a t) ∧
      (∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → (F.p n : ℤ) < a * |t - t'|) := by
    intro j
    induction j with
    | zero => exact ⟨1, le_rfl, Eventually.of_forall fun n => ⟨∅, rfl, by simp, by simp, by simp⟩⟩
    | succ j ih =>
      obtain ⟨a, ha, hT⟩ := ih
      obtain ⟨K, hK, hx⟩ := bad (2 * a) (by omega)
      refine ⟨max (4 * K) (2 * a), le_trans (by omega) (le_max_right _ _), ?_⟩
      filter_upwards [hT, hx, eventually_small F c hH K hK] with n ⟨T, hTc, hTs, hTm, hTsep⟩
        ⟨i, x, hxS, h1, h2, h3⟩ ⟨_, hL, _⟩
      have key := fun t (ht : t ∈ T) => step_arith ha hK h1 h2 (hL i) h3 (hTm t ht)
      have hxT : x ∉ T := by
        intro hxT
        have := (key x hxT).2
        simp at this
        have : (0 : ℤ) ≤ F.p n := by positivity
        omega
      refine ⟨insert x T, by rw [card_insert_of_notMem hxT, hTc], ?_, ?_, ?_⟩
      · intro t ht
        rcases mem_insert.1 ht with rfl | ht
        · exact ⟨i, hxS⟩
        · exact hTs t ht
      · intro t ht
        rcases mem_insert.1 ht with rfl | ht
        · exact mid_of_far hK (le_max_left _ _) h1 h2 (hL i)
        · exact (hTm t ht).mono (F.fact n).out.pos (le_trans (by omega) (le_max_right _ _))
      · intro t ht t' ht' hne
        have mono : ∀ u v, (F.p n : ℤ) < a * |u - v| →
            (F.p n : ℤ) < (max (4 * K) (2 * a) : ℕ) * |u - v| := by
          intro u v h
          have : (a : ℤ) ≤ (max (4 * K) (2 * a) : ℕ) := by
            push_cast; exact le_trans (by omega) (le_max_right _ _)
          have := mul_le_mul_of_nonneg_right this (abs_nonneg (u - v))
          linarith
        rcases mem_insert.1 ht with e | hT1 <;> rcases mem_insert.1 ht' with e' | hT2
        · exact absurd (e.trans e'.symm) hne
        · rw [e, abs_sub_comm]; exact (key t' hT2).2
        · rw [e']; exact (key t hT1).2
        · exact mono t t' (hTsep t hT1 t' hT2 hne)
  obtain ⟨a, ha, hT⟩ := claim (3 * B + 1)
  obtain ⟨n, ⟨T, hTc, hTs, hTm, hTsep⟩, hBn⟩ := (hT.and (hB a ha)).exists
  have := sep_union hBn T hTs hTm hTsep
  omega

/-- What the finite lemmas use at one index: every point is a core point (`4x ≤ p + w`), a high point
(`L − x ≤ w`) or an outlier in `Mid · m`; and `|2L − p|, |q| ≤ w`. -/
structure Good {p : ℕ} (c : LiftCfg p) (w : ℤ) (m : ℕ) : Prop where
  cls : ∀ i, ∀ x ∈ c.S i, 4 * x ≤ p + w ∨ c.L i - x ≤ w ∨ Mid p m x
  hL : ∀ i, |2 * c.L i - p| ≤ w
  hq : |c.q| ≤ w

/-- The scale `K` at index `n`: the largest `K ≤ n` with `Cls · K m`. -/
noncomputable def kn (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (m n : ℕ) : ℕ := by
  classical exact Nat.findGreatest (fun K => Cls (F.p n) (c n) K m) n

/-- The diagonal scale. -/
noncomputable def wsc (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (m n : ℕ) : ℤ :=
  (F.p n : ℤ) / (max (kn F c m n) 1 : ℕ) + |2 * (c n).L 0 - F.p n| + |2 * (c n).L 1 - F.p n| +
    |2 * (c n).L 2 - F.p n| + |(c n).q| + (Nat.sqrt (F.p n * (c n).W.toNat) : ℕ)

theorem cls_mono {p : ℕ} {c : LiftCfg p} {K K' m : ℕ} (h : Cls p c K m) (hK : K' ≤ K) :
    Cls p c K' m := by
  intro i x hx
  have hK' : (K' : ℤ) ≤ K := by exact_mod_cast hK
  have hp : (0 : ℤ) ≤ p := by positivity
  rcases h i x hx with h1 | h1 | h1
  · left
    rcases le_or_gt (4 * x - p) 0 with h0 | h0
    · have : (K' : ℤ) * (4 * x - p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
      linarith
    · exact le_trans (mul_le_mul_of_nonneg_right hK' h0.le) h1
  · right; left
    rcases le_or_gt (c.L i - x) 0 with h0 | h0
    · have : (K' : ℤ) * (c.L i - x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
      linarith
    · exact le_trans (mul_le_mul_of_nonneg_right hK' h0.le) h1
  · right; right; exact h1

/-- **The diagonal scale** `w = o(p)`, `W = o(w)`, with `Good` eventually. -/
theorem scale_of_gap (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hH : HalfSetting F c)
    (hG : GapStmt F c) : ∃ m : ℕ, 1 ≤ m ∧ (∀ K : ℕ, ∀ᶠ n in Uf, (K : ℤ) * wsc F c m n ≤ F.p n) ∧
      (∀ M : ℕ, ∀ᶠ n in Uf, (M : ℤ) * (c n).W ≤ wsc F c m n) ∧ ∀ᶠ n in Uf, Good (c n) (wsc F c m n) m := by
  classical
  obtain ⟨m, hm, hcls⟩ := hG
  refine ⟨m, hm, ?_, ?_, ?_⟩
  · -- `K w ≤ p`
    intro K
    set K6 := 6 * K + 1 with hK6
    have hev : ∀ᶠ n in Uf, K6 ≤ kn F c m n := by
      filter_upwards [hcls K6, eventually_ge_atTop_of_hyper K6] with n hn hnK
      exact Nat.le_findGreatest hnK hn
    filter_upwards [hev, eventually_small F c hH K6 (by omega),
      eventually_small F c hH (K6 * K6) (Nat.mul_pos (by omega) (by omega))] with n hk ⟨_, hL, hq⟩ ⟨hW, _, _⟩
    have hp : (0 : ℤ) ≤ F.p n := by positivity
    have hK6' : (1 : ℤ) ≤ K6 := by rw [hK6]; push_cast; omega
    set kk := kn F c m n
    -- the first term
    have t1 : (K6 : ℤ) * ((F.p n : ℤ) / (max kk 1 : ℕ)) ≤ F.p n := by
      have hkpos : (0 : ℤ) < (max kk 1 : ℕ) := by exact_mod_cast (show 0 < max kk 1 by omega)
      have h1 : ((F.p n : ℤ) / (max kk 1 : ℕ)) * (max kk 1 : ℕ) ≤ F.p n :=
        Int.ediv_mul_le _ (ne_of_gt hkpos)
      have h2 : (K6 : ℤ) ≤ (max kk 1 : ℕ) := by exact_mod_cast le_trans hk (le_max_left _ _)
      have h3 : 0 ≤ (F.p n : ℤ) / (max kk 1 : ℕ) := Int.ediv_nonneg hp hkpos.le
      nlinarith
    -- the square-root term
    have t6 : (K6 : ℤ) * (Nat.sqrt (F.p n * (c n).W.toNat) : ℕ) ≤ F.p n := by
      have hWnn : (0 : ℤ) ≤ (c n).W := le_of_lt (LiftCfg.W_toConfig (c n) ▸ (c n).toConfig.W_pos)
      have hW' : ((c n).W.toNat : ℤ) = (c n).W := Int.toNat_of_nonneg hWnn
      have hWn : K6 * K6 * (c n).W.toNat ≤ F.p n := by
        have : ((K6 * K6 : ℕ) : ℤ) * (c n).W ≤ F.p n := hW
        rw [← hW'] at this; exact_mod_cast this
      have hs := Nat.sqrt_le' (F.p n * (c n).W.toNat)
      set s := Nat.sqrt (F.p n * (c n).W.toNat)
      have : (K6 * s) * (K6 * s) ≤ F.p n * F.p n := by
        calc (K6 * s) * (K6 * s) = (K6 * K6) * (s * s) := by ring
          _ ≤ (K6 * K6) * (F.p n * (c n).W.toNat) := Nat.mul_le_mul_left _ (by nlinarith [hs])
          _ = (K6 * K6 * (c n).W.toNat) * F.p n := by ring
          _ ≤ F.p n * F.p n := Nat.mul_le_mul_right _ hWn
      have := Nat.mul_self_le_mul_self_iff.1 this
      exact_mod_cast this
    have hK0 : (0 : ℤ) ≤ K := by positivity
    have e : (6 : ℤ) * K ≤ K6 := by rw [hK6]; push_cast; omega
    unfold wsc
    have := hL 0; have := hL 1; have := hL 2
    nlinarith [abs_nonneg (2 * (c n).L 0 - F.p n), abs_nonneg (2 * (c n).L 1 - F.p n),
      abs_nonneg (2 * (c n).L 2 - F.p n), abs_nonneg (c n).q,
      Int.ediv_nonneg hp (show (0 : ℤ) ≤ (max kk 1 : ℕ) by positivity),
      (show (0 : ℤ) ≤ (Nat.sqrt (F.p n * (c n).W.toNat) : ℕ) by positivity)]
  · -- `M W ≤ w`
    intro M
    filter_upwards [eventually_small F c hH (M * M + 1) (by omega)] with n ⟨hW, _, _⟩
    have hWpos : (0 : ℤ) < (c n).W := LiftCfg.W_toConfig (c n) ▸ (c n).toConfig.W_pos
    have hW' : ((c n).W.toNat : ℤ) = (c n).W := Int.toNat_of_nonneg hWpos.le
    have hWn : (M * M + 1) * (c n).W.toNat ≤ F.p n := by
      have : ((M * M + 1 : ℕ) : ℤ) * (c n).W ≤ F.p n := hW
      rw [← hW'] at this; exact_mod_cast this
    have hsq : M * (c n).W.toNat ≤ Nat.sqrt (F.p n * (c n).W.toNat) := by
      rw [Nat.le_sqrt]
      have h1 : 1 ≤ (c n).W.toNat := by omega
      calc M * (c n).W.toNat * (M * (c n).W.toNat) = (M * M * (c n).W.toNat) * (c n).W.toNat := by
            ring
        _ ≤ ((M * M + 1) * (c n).W.toNat) * (c n).W.toNat :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ ≤ F.p n * (c n).W.toNat := Nat.mul_le_mul_right _ hWn
    have hsq' : (M : ℤ) * (c n).W ≤ (Nat.sqrt (F.p n * (c n).W.toNat) : ℕ) := by
      rw [← hW']; exact_mod_cast hsq
    have hp : (0 : ℤ) ≤ F.p n := by positivity
    unfold wsc
    have := Int.ediv_nonneg hp (show (0 : ℤ) ≤ (max (kn F c m n) 1 : ℕ) by positivity)
    have := abs_nonneg (2 * (c n).L 0 - F.p n); have := abs_nonneg (2 * (c n).L 1 - F.p n)
    have := abs_nonneg (2 * (c n).L 2 - F.p n); have := abs_nonneg (c n).q
    linarith
  · -- `Good`
    filter_upwards [hcls 1, eventually_ge_atTop_of_hyper 1] with n h1 hn1
    have hk1 : 1 ≤ kn F c m n := Nat.le_findGreatest hn1 h1
    have hspec : Cls (F.p n) (c n) (kn F c m n) m := by
      have := Nat.findGreatest_spec (P := fun K => Cls (F.p n) (c n) K m) hn1 h1
      exact this
    have hp : (0 : ℤ) ≤ F.p n := by positivity
    set kk := kn F c m n
    have hmax : (max kk 1 : ℕ) = kk := max_eq_left hk1
    have hkpos : (0 : ℤ) < kk := by exact_mod_cast hk1
    have hle : ∀ y : ℤ, (kk : ℤ) * y ≤ F.p n → y ≤ (F.p n : ℤ) / (max kk 1 : ℕ) := by
      intro y hy; rw [hmax]; exact (Int.le_ediv_iff_mul_le hkpos).2 (by linarith)
    have hrest : 0 ≤ |2 * (c n).L 0 - F.p n| + |2 * (c n).L 1 - F.p n| +
        |2 * (c n).L 2 - F.p n| + |(c n).q| + (Nat.sqrt (F.p n * (c n).W.toNat) : ℕ) := by positivity
    have hw : ∀ y : ℤ, (kk : ℤ) * y ≤ F.p n → y ≤ wsc F c m n := by
      intro y hy; have := hle y hy; unfold wsc; linarith
    refine ⟨fun i x hx => ?_, fun i => ?_, ?_⟩
    · rcases hspec i x hx with h | h | h
      · left; have := hw _ h; linarith
      · right; left; exact hw _ h
      · right; right; exact h
    · unfold wsc
      have := Int.ediv_nonneg hp (show (0 : ℤ) ≤ (max kk 1 : ℕ) by positivity)
      have := abs_nonneg (2 * (c n).L 0 - F.p n); have := abs_nonneg (2 * (c n).L 1 - F.p n)
      have := abs_nonneg (2 * (c n).L 2 - F.p n); have := abs_nonneg (c n).q
      have : (0 : ℤ) ≤ (Nat.sqrt (F.p n * (c n).W.toNat) : ℕ) := by positivity
      fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
    · unfold wsc
      have := Int.ediv_nonneg hp (show (0 : ℤ) ≤ (max kk 1 : ℕ) by positivity)
      have := abs_nonneg (2 * (c n).L 0 - F.p n); have := abs_nonneg (2 * (c n).L 1 - F.p n)
      have := abs_nonneg (2 * (c n).L 2 - F.p n)
      have : (0 : ℤ) ≤ (Nat.sqrt (F.p n * (c n).W.toNat) : ℕ) := by positivity
      linarith

end Out

end BridgePlan.HalfB
