import P.Bridge.Defs

/-!
# §8 part B: the grids (paper w6-c8.tex, Lemmas integers, gridcontacts, table, noholes, tworows,
Prop. C8), as a finite statement at one prime

Everything here is exact integer and `ZMod p` combinatorics; the analytic input (Hausdorff
closeness of the normalized sides to the normal form `E`) enters only through the integer lifts
`L q k`, the cuts `c k` and the inequalities required by Lemma integers.
-/

open Finset

namespace BridgePlan.Contact

set_option linter.unusedSectionVars false

/-- the holes of `L` in `[a, b]` -/
def holes (L : Finset ℤ) (a b : ℤ) : ℕ := ((Finset.Icc a b).filter (fun u => u ∉ L)).card

lemma holes_window (L : Finset ℤ) {m c h : ℤ} (h0 : 0 ≤ h) (hc : h ≤ c - m) :
    (h + 1 : ℤ) - ((Finset.Icc 0 h).filter (fun u => m + u ∈ L)).card ≤ holes L m c := by
  classical
  have hsub : (Finset.Icc m (m + h)).filter (fun u => u ∉ L) ⊆ (Finset.Icc m c).filter (fun u => u ∉ L) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_Icc] at hu ⊢
    exact ⟨⟨hu.1.1, by linarith [hu.1.2]⟩, hu.2⟩
  have h1 := Finset.card_le_card hsub
  have h2 : ((Finset.Icc m (m + h)).filter (fun u => u ∈ L)).card +
      ((Finset.Icc m (m + h)).filter (fun u => u ∉ L)).card = (Finset.Icc m (m + h)).card :=
    Finset.card_filter_add_card_filter_not (fun u => u ∈ L)
  have h3 : ((Finset.Icc m (m + h)).filter (fun u => u ∈ L)).card =
      ((Finset.Icc 0 h).filter (fun u => m + u ∈ L)).card := by
    refine Finset.card_bij (fun u _ => u - m) (fun u hu => ?_) (fun u _ v _ e => by linarith)
      (fun v hv => ⟨m + v, ?_, by ring⟩)
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hu ⊢
      exact ⟨⟨by linarith, by linarith⟩, by rw [show m + (u - m) = u by ring]; exact hu.2⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hv ⊢
      exact ⟨⟨by linarith, by linarith⟩, hv.2⟩
  have h4 : ((Finset.Icc m (m + h)).card : ℤ) = h + 1 := by
    rw [Int.card_Icc]; omega
  unfold holes
  have : (((Finset.Icc m (m + h)).filter (fun u => u ∉ L)).card : ℤ) +
      ((Finset.Icc 0 h).filter (fun u => m + u ∈ L)).card = h + 1 := by
    rw [← h4, ← h3, add_comm]; exact_mod_cast h2
  have h1' : (((Finset.Icc m (m + h)).filter (fun u => u ∉ L)).card : ℤ) ≤
      ((Finset.Icc m c).filter (fun u => u ∉ L)).card := by exact_mod_cast h1
  linarith

/-- two windows of opposite orientation without a forbidden sum have at most `h + 1` points -/
lemma window_pair (L L' : Finset ℤ) {m m' h : ℤ} (h0 : 0 ≤ h)
    (hno : ∀ u v, m + u ∈ L → m' + v ∈ L' → u + v ≠ h) :
    (((Finset.Icc 0 h).filter (fun u => m + u ∈ L)).card : ℤ) +
      ((Finset.Icc 0 h).filter (fun u => m' + u ∈ L')).card ≤ h + 1 := by
  classical
  set O := (Finset.Icc 0 h).filter (fun u => m + u ∈ L)
  set O' := (Finset.Icc 0 h).filter (fun u => m' + u ∈ L')
  have hdis : Disjoint O (O'.image (fun v => h - v)) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu'
    simp only [O, O', Finset.mem_filter] at hu hv
    exact hno _ _ hu.2 hv.2 (by ring)
  have hsub : O ∪ O'.image (fun v => h - v) ⊆ Finset.Icc 0 h := by
    intro u hu
    rcases Finset.mem_union.1 hu with hu | hu
    · exact (Finset.mem_filter.1 hu).1
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
      have := (Finset.mem_filter.1 hv).1
      simp only [Finset.mem_Icc] at this ⊢; constructor <;> linarith
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _
    (fun a b e => by simpa using e)] at hcard
  rw [Int.card_Icc] at hcard
  have : ((h + 1 - 0).toNat : ℤ) = h + 1 := by omega
  have hc : ((O.card + O'.card : ℕ) : ℤ) ≤ ((h + 1 - 0).toNat : ℤ) := by exact_mod_cast hcard
  push_cast at hc; linarith

/-- **Lemma integers** -/
theorem three_ints (L : Fin 3 → Finset ℤ) (m c : Fin 3 → ℤ) (N : ℤ)
    (hm : ∀ q, m q ∈ L q) (hc : ∀ q, c q ∈ L q)
    (hno : ∀ q q' q'' : Fin 3, q ≠ q' → q' ≠ q'' → q ≠ q'' → ∀ z ∈ L q, ∀ z' ∈ L q', ∀ z'' ∈ L q'',
      z + z' + z'' ≠ N)
    (hh : ∀ q, N - (m 0 + m 1 + m 2) ≤ c q - m q) :
    N + 1 ≤ ∑ q, (m q + holes (L q) (m q) (c q)) ∧
      (∑ q, (m q + holes (L q) (m q) (c q)) = N + 1 → ∀ q, holes (L q) (m q) (c q) = 0) := by
  set h := N - (m 0 + m 1 + m 2)
  have hsumq : ∑ q, (m q + (holes (L q) (m q) (c q) : ℤ)) =
      (m 0 + m 1 + m 2) + (holes (L 0) (m 0) (c 0) + holes (L 1) (m 1) (c 1) + holes (L 2) (m 2) (c 2) : ℤ) := by
    rw [Fin.sum_univ_three]; ring
  have e0 : (0 : ℤ) ≤ holes (L 0) (m 0) (c 0) := Nat.cast_nonneg _
  have e1 : (0 : ℤ) ≤ holes (L 1) (m 1) (c 1) := Nat.cast_nonneg _
  have e2 : (0 : ℤ) ≤ holes (L 2) (m 2) (c 2) := Nat.cast_nonneg _
  rcases lt_or_ge h 0 with hneg | hpos
  · constructor
    · rw [hsumq]; simp only [h] at hneg; linarith
    · intro he q
      rw [hsumq] at he
      have := Nat.zero_le (holes (L 0) (m 0) (c 0))
      have := Nat.zero_le (holes (L 1) (m 1) (c 1))
      have := Nat.zero_le (holes (L 2) (m 2) (c 2))
      fin_cases q <;> simp <;> omega
  · -- the windows
    have pair : ∀ q q' q'' : Fin 3, q ≠ q' → q' ≠ q'' → q ≠ q'' →
        (h + 1 : ℤ) ≤ holes (L q) (m q) (c q) + holes (L q') (m q') (c q') := by
      intro q q' q'' d1 d2 d3
      have w1 := holes_window (L q) hpos (hh q)
      have w2 := holes_window (L q') hpos (hh q')
      have wp := window_pair (L q) (L q') (m := m q) (m' := m q') (h := h) hpos (fun u v hu hv huv =>
        hno q q' q'' d1 d2 d3 _ hu _ hv _ (hm q'') (by
          have e : m q + m q' + m q'' = m 0 + m 1 + m 2 := by
            fin_cases q <;> fin_cases q' <;> fin_cases q'' <;> simp_all <;> ring
          rw [show m q + u + (m q' + v) + m q'' = (m q + m q' + m q'') + (u + v) by ring, e, huv]
          simp only [h]; ring))
      linarith
    have p01 := pair 0 1 2 (by decide) (by decide) (by decide)
    have p12 := pair 1 2 0 (by decide) (by decide) (by decide)
    have p02 := pair 0 2 1 (by decide) (by decide) (by decide)
    constructor
    · rw [hsumq]; simp only [h] at p01 p12 p02 ⊢; linarith
    · intro he
      rw [hsumq] at he
      exfalso; simp only [h] at p01 p12 p02; linarith

open LowDensity

/-- **the finite data of the grid argument at one prime**: normalized sides `Y q`, their integer
lifts `L q k` (side `q`, label `k`), the cuts `c k`, the sign `ε`, the widths `w`, and the
inequalities of Lemma integers for the lower and upper contacts -/
structure GridData (p : ℕ) [Fact p.Prime] where
  Y : Fin 3 → Finset (ZMod p)
  L : Fin 3 → Fin 3 → Finset ℤ
  c : Fin 3 → ℤ
  ε : ℤ
  w : Fin 3 → ℝ
  hε : ε = 1 ∨ ε = -1
  wsum : w 0 + w 1 + w 2 = 1
  wneg : ε = -1 → 2 * w 0 + w 1 = 1 ∧ w 1 + 2 * w 2 = 1
  adm : Admissible (Y 0) (Y 1) (Y 2)
  r2 : 2 ≤ trioR (Y 0) (Y 1) (Y 2)
  hc : ∀ q k, c k ∈ L q k
  mem : ∀ q k z, z ∈ L q k → ((z : ZMod p)) ∈ Y q
  inj : ∀ q k k' z z', z ∈ L q k → z' ∈ L q k' → (z : ZMod p) = z' → k = k' ∧ z = z'
  onto : ∀ q a, a ∈ Y q → ∃ k, ∃ z ∈ L q k, (z : ZMod p) = a
  low : ∀ (κ : Fin 3 → Fin 3) (n : ℤ), ε * ((κ 0 : ℕ) + (κ 1 : ℕ) + (κ 2 : ℕ) : ℤ) = 4 * n → ∀ q,
    n * p - ∑ q', (L q' (κ q')).min' ⟨c (κ q'), hc q' (κ q')⟩ ≤
      c (κ q) - (L q (κ q)).min' ⟨c (κ q), hc q (κ q)⟩
  up : ∀ (κ : Fin 3 → Fin 3) (n : ℤ), ∑ q, ((ε : ℝ) * (κ q : ℕ) + w (κ q)) = 4 * n → ∀ q,
    -(n * p) + ∑ q', (L q' (κ q')).max' ⟨c (κ q'), hc q' (κ q')⟩ ≤
      (L q (κ q)).max' ⟨c (κ q), hc q (κ q)⟩ - c (κ q)

namespace GridData

variable {p : ℕ} [Fact p.Prime] (G : GridData p)

/-- least and largest lift -/
def lo (q k : Fin 3) : ℤ := (G.L q k).min' ⟨G.c k, G.hc q k⟩
def hi (q k : Fin 3) : ℤ := (G.L q k).max' ⟨G.c k, G.hc q k⟩
/-- lower and upper holes, effective start and end -/
def hm (q k : Fin 3) : ℕ := holes (G.L q k) (G.lo q k) (G.c k)
def hp (q k : Fin 3) : ℕ := holes (G.L q k) (G.c k) (G.hi q k)
def S (q k : Fin 3) : ℤ := G.lo q k + G.hm q k
def E (q k : Fin 3) : ℤ := G.hi q k - G.hp q k

lemma lo_mem (q k : Fin 3) : G.lo q k ∈ G.L q k := Finset.min'_mem _ _
lemma hi_mem (q k : Fin 3) : G.hi q k ∈ G.L q k := Finset.max'_mem _ _
lemma lo_le (q k : Fin 3) {z : ℤ} (hz : z ∈ G.L q k) : G.lo q k ≤ z := Finset.min'_le _ _ hz
lemma le_hi (q k : Fin 3) {z : ℤ} (hz : z ∈ G.L q k) : z ≤ G.hi q k := Finset.le_max' _ _ hz

/-- no forbidden sums among lifts: the sum of three lifts is never `0 mod p` -/
lemma no_sum (κ : Fin 3 → Fin 3) (N : ℤ) (hN : ((N : ℤ) : ZMod p) = 0) :
    ∀ q q' q'' : Fin 3, q ≠ q' → q' ≠ q'' → q ≠ q'' → ∀ z ∈ G.L q (κ q), ∀ z' ∈ G.L q' (κ q'),
      ∀ z'' ∈ G.L q'' (κ q''), z + z' + z'' ≠ N := by
  intro q q' q'' d1 d2 d3 z hz z' hz' z'' hz'' he
  have h := G.adm.2.2.2.1
  have m := G.mem q _ z hz
  have m' := G.mem q' _ z' hz'
  have m'' := G.mem q'' _ z'' hz''
  have hs : ((z : ℤ) : ZMod p) + ((z' : ℤ) : ZMod p) + ((z'' : ℤ) : ZMod p) = 0 := by
    rw [← hN, ← he]; push_cast; ring
  fin_cases q <;> fin_cases q' <;> fin_cases q'' <;> simp at d1 d2 d3 m m' m'' <;>
    first
    | exact h _ m _ m' _ m'' (by simpa using hs)
    | exact h _ m _ m'' _ m' (by rw [← hs]; ring)
    | exact h _ m' _ m _ m'' (by rw [← hs]; ring)
    | exact h _ m' _ m'' _ m (by rw [← hs]; ring)
    | exact h _ m'' _ m _ m' (by rw [← hs]; ring)
    | exact h _ m'' _ m' _ m (by rw [← hs]; ring)

/-- **grid contacts, lower** -/
theorem lower (κ : Fin 3 → Fin 3) (n : ℤ)
    (hκ : G.ε * ((κ 0 : ℕ) + (κ 1 : ℕ) + (κ 2 : ℕ) : ℤ) = 4 * n) :
    n * p + 1 ≤ ∑ q, G.S q (κ q) ∧ (∑ q, G.S q (κ q) = n * p + 1 → ∀ q, G.hm q (κ q) = 0) := by
  have key := three_ints (fun q => G.L q (κ q)) (fun q => G.lo q (κ q)) (fun q => G.c (κ q)) (n * p)
    (fun q => G.lo_mem q _) (fun q => G.hc q _)
    (G.no_sum κ (n * p) (by push_cast; simp)) (fun q => by
      have := G.low κ n hκ q
      rw [Fin.sum_univ_three] at this; exact this)
  exact ⟨key.1, key.2⟩

lemma holes_neg (L : Finset ℤ) (a b : ℤ) : holes (L.image (fun z => -z)) (-b) (-a) = holes L a b := by
  classical
  unfold holes
  refine Finset.card_bij (fun u _ => -u) (fun u hu => ?_) (fun u _ v _ e => by simpa using e)
    (fun v hv => ⟨-v, ?_, by simp⟩)
  · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at hu ⊢
    refine ⟨⟨by linarith, by linarith⟩, fun hm => hu.2 ⟨-u, hm, by simp⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at hv ⊢
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rintro ⟨z, hz, hz'⟩
    exact hv.2 (by rw [← neg_neg v, ← hz']; simpa using hz)

/-- **grid contacts, upper** -/
theorem upper (κ : Fin 3 → Fin 3) (n : ℤ)
    (hκ : ∑ q, ((G.ε : ℝ) * (κ q : ℕ) + G.w (κ q)) = 4 * n) :
    ∑ q, G.E q (κ q) ≤ n * p - 1 ∧ (∑ q, G.E q (κ q) = n * p - 1 → ∀ q, G.hp q (κ q) = 0) := by
  classical
  have key := three_ints (fun q => (G.L q (κ q)).image (fun z => -z)) (fun q => -G.hi q (κ q))
    (fun q => -G.c (κ q)) (-(n * p))
    (fun q => Finset.mem_image.2 ⟨_, G.hi_mem q _, rfl⟩)
    (fun q => Finset.mem_image.2 ⟨_, G.hc q _, rfl⟩)
    (fun q q' q'' d1 d2 d3 z hz z' hz' z'' hz'' he => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hz'
      obtain ⟨y'', hy'', rfl⟩ := Finset.mem_image.1 hz''
      exact G.no_sum κ (n * p) (by push_cast; simp) q q' q'' d1 d2 d3 y hy y' hy' y'' hy''
        (by linarith))
    (fun q => by
      have := G.up κ n hκ q
      rw [Fin.sum_univ_three] at this
      show -(n * p) - (-G.hi 0 (κ 0) + -G.hi 1 (κ 1) + -G.hi 2 (κ 2)) ≤ -G.c (κ q) - -G.hi q (κ q)
      simp only [hi] at this ⊢
      linarith)
  simp only [holes_neg] at key
  have e : ∀ q, -G.hi q (κ q) + (holes (G.L q (κ q)) (G.c (κ q)) (G.hi q (κ q)) : ℤ) =
      -G.E q (κ q) := fun q => by simp only [E, hp]; ring
  simp only [e, Finset.sum_neg_distrib] at key
  refine ⟨by linarith [key.1], fun h => key.2 (by linarith)⟩

end GridData

lemma card_of_holes (L : Finset ℤ) {lo hi c : ℤ} (hsub : ∀ z ∈ L, lo ≤ z ∧ z ≤ hi) (hcL : c ∈ L)
    (h1 : lo ≤ c) (h2 : c ≤ hi) :
    (L.card : ℤ) = (hi - holes L c hi) - (lo + holes L lo c) + 1 := by
  classical
  have hL : L = (Finset.Icc lo hi).filter (fun u => u ∈ L) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun h => ⟨hsub z h, h⟩, fun h => h.2⟩
  have hsplit : Finset.Icc lo hi = Finset.Icc lo c ∪ Finset.Ioc c hi := by
    ext z; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hdis : Disjoint (Finset.Icc lo c) (Finset.Ioc c hi) := by
    rw [Finset.disjoint_left]; intro z h h'
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h h'; omega
  have hhi : holes L c hi = ((Finset.Ioc c hi).filter (fun u => u ∉ L)).card := by
    unfold holes; congr 1; ext z
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨a, b⟩, h⟩
      refine ⟨⟨lt_of_le_of_ne a (fun e => h (e ▸ hcL)), b⟩, h⟩
    · rintro ⟨⟨a, b⟩, h⟩; exact ⟨⟨a.le, b⟩, h⟩
  have c1 := Finset.card_filter_add_card_filter_not (s := Finset.Icc lo c) (fun u => u ∈ L)
  have c2 := Finset.card_filter_add_card_filter_not (s := Finset.Ioc c hi) (fun u => u ∈ L)
  have k1 : ((Finset.Icc lo c).card : ℤ) = c - lo + 1 := by rw [Int.card_Icc]; omega
  have k2 : ((Finset.Ioc c hi).card : ℤ) = hi - c := by rw [Int.card_Ioc]; omega
  have hcard : L.card = ((Finset.Icc lo c).filter (fun u => u ∈ L)).card +
      ((Finset.Ioc c hi).filter (fun u => u ∈ L)).card := by
    conv_lhs => rw [hL, hsplit, Finset.filter_union]
    exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdis)
  unfold holes at hhi ⊢
  rw [hhi]
  have c1' : (((Finset.Icc lo c).filter (fun u => u ∈ L)).card : ℤ) +
      ((Finset.Icc lo c).filter (fun u => u ∉ L)).card = c - lo + 1 := by rw [← k1]; exact_mod_cast c1
  have c2' : (((Finset.Ioc c hi).filter (fun u => u ∈ L)).card : ℤ) +
      ((Finset.Ioc c hi).filter (fun u => u ∉ L)).card = hi - c := by rw [← k2]; exact_mod_cast c2
  have hcard' : (L.card : ℤ) = ((Finset.Icc lo c).filter (fun u => u ∈ L)).card +
      ((Finset.Ioc c hi).filter (fun u => u ∈ L)).card := by exact_mod_cast hcard
  linarith

namespace GridData

variable {p : ℕ} [Fact p.Prime] (G : GridData p)

lemma card_L (q k : Fin 3) : ((G.L q k).card : ℤ) = G.E q k - G.S q k + 1 := by
  have := card_of_holes (G.L q k) (fun z hz => ⟨G.lo_le q k hz, G.le_hi q k hz⟩) (G.hc q k)
    (G.lo_le q k (G.hc q k)) (G.le_hi q k (G.hc q k))
  simp only [E, S, hp, hm]; linarith

lemma card_Y (q : Fin 3) : ((G.Y q).card : ℤ) = ∑ k, (G.E q k - G.S q k + 1) := by
  classical
  have himg : G.Y q = (Finset.univ.biUnion (fun k => G.L q k)).image (fun z : ℤ => (z : ZMod p)) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro ha
      obtain ⟨k, z, hz, rfl⟩ := G.onto q a ha
      exact ⟨z, ⟨k, hz⟩, rfl⟩
    · rintro ⟨z, ⟨k, hz⟩, rfl⟩
      exact G.mem q k z hz
  have hinj : Set.InjOn (fun z : ℤ => (z : ZMod p)) (Finset.univ.biUnion (fun k => G.L q k) : Set ℤ) := by
    intro z hz z' hz' e
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion,
      Finset.mem_coe] at hz hz'
    obtain ⟨k, hk⟩ := hz
    obtain ⟨k', hk'⟩ := hz'
    exact (G.inj q k k' z z' hk hk' e).2
  rw [himg, Finset.card_image_of_injOn hinj, Finset.card_biUnion]
  · push_cast
    exact Finset.sum_congr rfl fun k _ => G.card_L q k
  · intro k _ k' _ hkk
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz hz'
    exact hkk (G.inj q k k' z z hz hz' rfl).1

lemma sum3 {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) (i : Fin 3) :
    ∑ q, f q = f i + f (i + 1) + f (i + 2) := by
  rw [Fin.sum_univ_three]; fin_cases i <;> simp <;> abel

/-- the lower slacks -/
def d0 : ℤ := ∑ q, G.S q 0 - 1
def dd (i : Fin 3) : ℤ := G.S i 0 + G.S (i + 1) 2 + G.S (i + 2) 2 - G.ε * p - 1
def ee (i : Fin 3) : ℤ := G.S i 2 + G.S (i + 1) 1 + G.S (i + 2) 1 - G.ε * p - 1

/-- the label triples of the slacks -/
def κd (i : Fin 3) : Fin 3 → Fin 3 := fun q => if q = i then 0 else 2
def κe (i : Fin 3) : Fin 3 → Fin 3 := fun q => if q = i then 2 else 1

lemma d0_nonneg : 0 ≤ G.d0 ∧ (G.d0 = 0 → ∀ q, G.hm q 0 = 0) := by
  have := G.lower (fun _ => 0) 0 (by simp)
  simp only [zero_mul, zero_add] at this
  exact ⟨by simp only [d0]; linarith [this.1], fun h => this.2 (by simp only [d0] at h; linarith)⟩

lemma dd_nonneg (i : Fin 3) : 0 ≤ G.dd i ∧ (G.dd i = 0 → ∀ q, G.hm q (κd i q) = 0) := by
  have hs : ∑ q, G.S q (κd i q) = G.S i 0 + G.S (i + 1) 2 + G.S (i + 2) 2 := by
    rw [sum3 _ i]; simp [κd]
  have := G.lower (κd i) G.ε (by fin_cases i <;> simp [κd] <;> ring)
  rw [hs] at this
  exact ⟨by simp only [dd]; linarith [this.1], fun h => this.2 (by simp only [dd] at h; linarith)⟩

lemma ee_nonneg (i : Fin 3) : 0 ≤ G.ee i ∧ (G.ee i = 0 → ∀ q, G.hm q (κe i q) = 0) := by
  have hs : ∑ q, G.S q (κe i q) = G.S i 2 + G.S (i + 1) 1 + G.S (i + 2) 1 := by
    rw [sum3 _ i]; simp [κe]
  have := G.lower (κe i) G.ε (by fin_cases i <;> simp [κe] <;> ring)
  rw [hs] at this
  exact ⟨by simp only [ee]; linarith [this.1], fun h => this.2 (by simp only [ee] at h; linarith)⟩

end GridData

namespace GridData

variable {p : ℕ} [Fact p.Prime] (G : GridData p)

/-- upper slack of a bijection (`ε = 1`) -/
def sl (κ : Fin 3 → Fin 3) : ℤ := p - 1 - ∑ q, G.E q (κ q)

lemma sl_nonneg (he : G.ε = 1) (κ : Fin 3 → Fin 3) (hκ : Function.Bijective κ) :
    0 ≤ G.sl κ ∧ (G.sl κ = 0 → ∀ q, G.hp q (κ q) = 0) := by
  have hw : ∑ q, G.w (κ q) = 1 := by
    rw [hκ.sum_comp G.w, Fin.sum_univ_three]; exact G.wsum
  have hk : ∑ q, ((κ q : ℕ) : ℝ) = 3 := by
    rw [hκ.sum_comp (fun k : Fin 3 => ((k : ℕ) : ℝ)), Fin.sum_univ_three]; norm_num
  have := G.upper κ 1 (by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hk, hw, he]; norm_num)
  simp only [one_mul] at this
  exact ⟨by simp only [sl]; linarith [this.1], fun h => this.2 (by simp only [sl] at h; linarith)⟩

/-- upper slacks for `ε = −1` -/
def ff (i : Fin 3) : ℤ := -1 - (G.E i 1 + G.E (i + 1) 0 + G.E (i + 2) 0)
def gg (i : Fin 3) : ℤ := -(p : ℤ) - 1 - (G.E i 1 + G.E (i + 1) 2 + G.E (i + 2) 2)
def κf (i : Fin 3) : Fin 3 → Fin 3 := fun q => if q = i then 1 else 0
def κg (i : Fin 3) : Fin 3 → Fin 3 := fun q => if q = i then 1 else 2

lemma ff_nonneg (he : G.ε = -1) (i : Fin 3) : 0 ≤ G.ff i ∧ (G.ff i = 0 → ∀ q, G.hp q (κf i q) = 0) := by
  obtain ⟨w1, -⟩ := G.wneg he
  have hs : ∑ q, G.E q (κf i q) = G.E i 1 + G.E (i + 1) 0 + G.E (i + 2) 0 := by
    rw [sum3 _ i]; simp [κf]
  have := G.upper (κf i) 0 (by
    rw [sum3 _ i]; simp only [κf, if_pos rfl, he]
    fin_cases i <;> simp <;> linarith)
  rw [hs] at this
  simp only [zero_mul] at this
  exact ⟨by simp only [ff]; linarith [this.1], fun h => this.2 (by simp only [ff] at h; linarith)⟩

lemma gg_nonneg (he : G.ε = -1) (i : Fin 3) : 0 ≤ G.gg i ∧ (G.gg i = 0 → ∀ q, G.hp q (κg i q) = 0) := by
  obtain ⟨-, w2⟩ := G.wneg he
  have hs : ∑ q, G.E q (κg i q) = G.E i 1 + G.E (i + 1) 2 + G.E (i + 2) 2 := by
    rw [sum3 _ i]; simp [κg]
  have := G.upper (κg i) (-1) (by
    rw [sum3 _ i]; simp only [κg, if_pos rfl, he]
    fin_cases i <;> simp <;> linarith)
  rw [hs] at this
  exact ⟨by simp only [gg]; linarith [this.1], fun h => this.2 (by simp only [gg] at h; push_cast at h ⊢; linarith)⟩

/-- the total size -/
def Mt : ℤ := ∑ q, ((G.Y q).card : ℤ)

lemma Mt_eq : G.Mt = ∑ q, ∑ k, (G.E q k - G.S q k + 1) := Finset.sum_congr rfl fun q _ => G.card_Y q

/-- the lower half of the table: `3 d₀ + Σ d_i + 2 Σ e_i = 4 Σ S − 9εp − 12` -/
lemma Y4_eq : 3 * G.d0 + ∑ i, G.dd i + 2 * ∑ i, G.ee i =
    4 * ∑ q, ∑ k, G.S q k - 9 * G.ε * p - 12 := by
  simp only [d0, dd, ee, Fin.sum_univ_three]
  norm_num
  ring

lemma X2_pos_eq (he : G.ε = 1) :
    G.sl ![0, 1, 2] + G.sl ![0, 2, 1] + G.sl ![1, 0, 2] + G.sl ![1, 2, 0] + G.sl ![2, 0, 1] +
      G.sl ![2, 1, 0] = 6 * ((p : ℤ) - 1) - 2 * ∑ q, ∑ k, G.E q k := by
  simp only [sl, Fin.sum_univ_three]
  simp
  ring

lemma X2_neg_eq : ∑ i, (G.ff i + G.gg i) = -3 * (p : ℤ) - 6 - 2 * ∑ q, ∑ k, G.E q k := by
  simp only [ff, gg, Fin.sum_univ_three]
  norm_num
  ring

/-- **the table identity** -/
lemma table (X2 : ℤ) (hX : X2 = (if G.ε = 1 then 6 * ((p : ℤ) - 1) else -3 * (p : ℤ) - 6) -
      2 * ∑ q, ∑ k, G.E q k) :
    2 * X2 + (3 * G.d0 + ∑ i, G.dd i + 2 * ∑ i, G.ee i) = 3 * p + 12 - 4 * G.Mt := by
  rw [G.Y4_eq, G.Mt_eq, hX]
  simp only [Fin.sum_univ_three]
  rcases G.hε with he | he <;> simp [he] <;> ring

end GridData

theorem six_cover : ∀ q k : Fin 3, (![0, 1, 2] : Fin 3 → Fin 3) q = k ∨ (![0, 2, 1] : Fin 3 → Fin 3) q = k ∨
    (![1, 0, 2] : Fin 3 → Fin 3) q = k ∨ (![1, 2, 0] : Fin 3 → Fin 3) q = k ∨
    (![2, 0, 1] : Fin 3 → Fin 3) q = k ∨ (![2, 1, 0] : Fin 3 → Fin 3) q = k := by decide

lemma delta_nonneg {p : ℕ} [Fact p.Prime] (r : ℤ) (X Y Z : Finset (ZMod p)) : 0 ≤ delta r X Y Z := by
  unfold delta; split_ifs <;> norm_num

namespace GridData

variable {p : ℕ} [Fact p.Prime] (G : GridData p)

/-- the excess and the sizes -/
def r : ℤ := trioR (G.Y 0) (G.Y 1) (G.Y 2)

lemma Mt_r : G.Mt = p - G.r := by
  simp only [Mt, r, trioR, Fin.sum_univ_three]; ring

lemma size_ge (q : Fin 3) : G.r + 3 ≤ (G.Y q).card := by
  obtain ⟨-, -, -, -, h0, h1, h2⟩ := G.adm
  fin_cases q
  · have := delta_nonneg (trioR (G.Y 0) (G.Y 1) (G.Y 2)) (G.Y 0) (G.Y 1) (G.Y 2)
    simp only [r]; simp at h0 ⊢; linarith
  · have := delta_nonneg (trioR (G.Y 0) (G.Y 1) (G.Y 2)) (G.Y 1) (G.Y 0) (G.Y 2)
    simp only [r]; simp at h1 ⊢; linarith
  · have := delta_nonneg (trioR (G.Y 0) (G.Y 1) (G.Y 2)) (G.Y 2) (G.Y 0) (G.Y 1)
    simp only [r]; simp at h2 ⊢; linarith

lemma four_Mt : 3 * (p : ℤ) + 9 ≤ 4 * G.Mt := by
  have h := G.Mt_r
  have s0 := G.size_ge 0
  have s1 := G.size_ge 1
  have s2 := G.size_ge 2
  have : G.Mt = (G.Y 0).card + (G.Y 1).card + (G.Y 2).card := by
    simp only [Mt, Fin.sum_univ_three]
  linarith

include G in
lemma p_odd : (p : ℤ) % 2 = 1 := by
  have hp := (Fact.out : p.Prime)
  rcases hp.eq_two_or_odd with h2 | h2
  · exfalso
    have := G.four_Mt
    have hM := G.Mt_r
    have s0 := G.size_ge 0
    have r2 := G.r2
    subst h2
    simp only [r] at s0 hM
    push_cast at hM
    linarith [show (0 : ℤ) ≤ (G.Y 1).card from Nat.cast_nonneg _,
      show (0 : ℤ) ≤ (G.Y 2).card from Nat.cast_nonneg _, show G.Mt = (G.Y 0).card + (G.Y 1).card +
      (G.Y 2).card by simp only [Mt, Fin.sum_univ_three]]
  · omega

/-- **the table and no holes**: the upper slacks of `ε = 1` all vanish, those of `ε = −1` total
`1`; the lower slacks satisfy `3 d₀ + Σ d + 2 Σ e ≤ 3`; there are no holes -/
theorem noholes : (∀ q k, G.hm q k = 0) ∧ (∀ q k, G.hp q k = 0) ∧
    3 * G.d0 + ∑ i, G.dd i + 2 * ∑ i, G.ee i ≤ 3 ∧
    (G.ε = 1 → ∀ κ : Fin 3 → Fin 3, Function.Bijective κ → G.sl κ = 0) ∧
    (G.ε = -1 → ∑ i, (G.ff i + G.gg i) = 1) := by
  have h4 := G.four_Mt
  have hodd := p_odd G
  set Y4 := 3 * G.d0 + ∑ i, G.dd i + 2 * ∑ i, G.ee i with hY4
  have hd0 := G.d0_nonneg
  have hdd := G.dd_nonneg
  have hee := G.ee_nonneg
  have hD : 0 ≤ ∑ i, G.dd i := Finset.sum_nonneg fun i _ => (hdd i).1
  have hE : 0 ≤ ∑ i, G.ee i := Finset.sum_nonneg fun i _ => (hee i).1
  have Y40 : 0 ≤ Y4 := by rw [hY4]; linarith [hd0.1]
  -- the upper half
  have upper : (G.ε = 1 → ∀ κ : Fin 3 → Fin 3, Function.Bijective κ → G.sl κ = 0) ∧
      (G.ε = -1 → ∑ i, (G.ff i + G.gg i) = 1) ∧ Y4 ≤ 3 ∧ (∀ q k, G.hp q k = 0) := by
    rcases G.hε with he | he
    · set X2 := G.sl ![0, 1, 2] + G.sl ![0, 2, 1] + G.sl ![1, 0, 2] + G.sl ![1, 2, 0] +
        G.sl ![2, 0, 1] + G.sl ![2, 1, 0]
      have hb : ∀ κ : Fin 3 → Fin 3, Function.Bijective κ → 0 ≤ G.sl κ := fun κ h =>
        (G.sl_nonneg he κ h).1
      have b1 : Function.Bijective (![0, 1, 2] : Fin 3 → Fin 3) := by decide
      have b2 : Function.Bijective (![0, 2, 1] : Fin 3 → Fin 3) := by decide
      have b3 : Function.Bijective (![1, 0, 2] : Fin 3 → Fin 3) := by decide
      have b4 : Function.Bijective (![1, 2, 0] : Fin 3 → Fin 3) := by decide
      have b5 : Function.Bijective (![2, 0, 1] : Fin 3 → Fin 3) := by decide
      have b6 : Function.Bijective (![2, 1, 0] : Fin 3 → Fin 3) := by decide
      have hX : X2 = 6 * ((p : ℤ) - 1) - 2 * ∑ q, ∑ k, G.E q k := G.X2_pos_eq he
      have ht := G.table X2 (by rw [hX]; simp [he])
      have hX0 : X2 = 0 := by
        have hev : X2 % 2 = 0 := by rw [hX]; omega
        have := hb _ b1; have := hb _ b2; have := hb _ b3; have := hb _ b4; have := hb _ b5
        have := hb _ b6
        omega
      have z : ∀ κ ∈ [(![0, 1, 2] : Fin 3 → Fin 3), ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1],
          ![2, 1, 0]], G.sl κ = 0 := by
        have := hb _ b1; have := hb _ b2; have := hb _ b3; have := hb _ b4; have := hb _ b5
        have := hb _ b6
        intro κ hκ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
        rcases hκ with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      refine ⟨fun _ κ hκ => ?_, fun h => by rw [he] at h; norm_num at h, by linarith, fun q k => ?_⟩
      · obtain ⟨g, hg⟩ : ∃ g : Equiv.Perm (Fin 3), ⇑g = κ := ⟨Equiv.ofBijective κ hκ, rfl⟩
        subst hg
        have hall : ∀ g : Equiv.Perm (Fin 3), (⇑g = ![0, 1, 2]) ∨ (⇑g = ![0, 2, 1]) ∨
            (⇑g = ![1, 0, 2]) ∨ (⇑g = ![1, 2, 0]) ∨ (⇑g = ![2, 0, 1]) ∨ (⇑g = ![2, 1, 0]) := by
          decide
        rcases hall g with h | h | h | h | h | h <;> rw [h] <;> exact z _ (by simp)
      · rcases six_cover q k with h | h | h | h | h | h
        · rw [← h]; exact (G.sl_nonneg he _ b1).2 (z _ (by simp)) q
        · rw [← h]; exact (G.sl_nonneg he _ b2).2 (z _ (by simp)) q
        · rw [← h]; exact (G.sl_nonneg he _ b3).2 (z _ (by simp)) q
        · rw [← h]; exact (G.sl_nonneg he _ b4).2 (z _ (by simp)) q
        · rw [← h]; exact (G.sl_nonneg he _ b5).2 (z _ (by simp)) q
        · rw [← h]; exact (G.sl_nonneg he _ b6).2 (z _ (by simp)) q
    · set X2 := ∑ i, (G.ff i + G.gg i)
      have hX : X2 = -3 * (p : ℤ) - 6 - 2 * ∑ q, ∑ k, G.E q k := G.X2_neg_eq
      have ht := G.table X2 (by rw [hX]; simp [he])
      have hf := G.ff_nonneg he
      have hg := G.gg_nonneg he
      have hX0 : 0 ≤ X2 := Finset.sum_nonneg fun i _ => by linarith [(hf i).1, (hg i).1]
      have hodd' : X2 % 2 = 1 := by rw [hX]; omega
      have hX1 : X2 = 1 := by omega
      refine ⟨fun h => by rw [he] at h; norm_num at h, fun _ => hX1, by linarith, fun q k => ?_⟩
      have hs : X2 = (G.ff q + G.gg q) + (G.ff (q + 1) + G.gg (q + 1)) +
          (G.ff (q + 2) + G.gg (q + 2)) := sum3 _ q
      have f0 := (hf q).1
      have f1 := (hf (q + 1)).1
      have f2 := (hf (q + 2)).1
      have g0 := (hg q).1
      have g1 := (hg (q + 1)).1
      have g2 := (hg (q + 2)).1
      have n1 : q ≠ q + 1 := by fin_cases q <;> decide
      have n2 : q ≠ q + 2 := by fin_cases q <;> decide
      fin_cases k
      · -- label 0: in `ff (q+1)` and `ff (q+2)`
        by_cases h : G.ff (q + 1) = 0
        · have := (hf (q + 1)).2 h q; simpa [κf, n1] using this
        · have h' : G.ff (q + 2) = 0 := by omega
          have := (hf (q + 2)).2 h' q; simpa [κf, n2] using this
      · by_cases h : G.ff q = 0
        · have := (hf q).2 h q; simpa [κf] using this
        · have h' : G.gg q = 0 := by omega
          have := (hg q).2 h' q; simpa [κg] using this
      · by_cases h : G.gg (q + 1) = 0
        · have := (hg (q + 1)).2 h q; simpa [κg, n1] using this
        · have h' : G.gg (q + 2) = 0 := by omega
          have := (hg (q + 2)).2 h' q; simpa [κg, n2] using this
  obtain ⟨u1, u2, hY43, hp0⟩ := upper
  refine ⟨fun q k => ?_, hp0, hY43, u1, u2⟩
  have n1 : q ≠ q + 1 := by fin_cases q <;> decide
  have n2 : q ≠ q + 2 := by fin_cases q <;> decide
  have hs : ∑ i, G.ee i = G.ee q + G.ee (q + 1) + G.ee (q + 2) := sum3 _ q
  have hs' : ∑ i, G.dd i = G.dd q + G.dd (q + 1) + G.dd (q + 2) := sum3 _ q
  have e0 := (hee q).1
  have e1 := (hee (q + 1)).1
  have e2 := (hee (q + 2)).1
  have d1 := (hdd q).1
  have d2 := (hdd (q + 1)).1
  have d3 := (hdd (q + 2)).1
  by_cases hz : G.d0 = 0
  · fin_cases k
    · exact (hd0.2 hz) q
    · by_cases h : G.ee (q + 1) = 0
      · have := (hee (q + 1)).2 h q; simpa [κe, n1] using this
      · have h' : G.ee (q + 2) = 0 := by rw [hY4] at hY43; omega
        have := (hee (q + 2)).2 h' q; simpa [κe, n2] using this
    · by_cases h : G.ee q = 0
      · have := (hee q).2 h q; simpa [κe] using this
      · by_cases h' : G.dd (q + 1) = 0
        · have := (hdd (q + 1)).2 h' q; simpa [κd, n1] using this
        · have h'' : G.dd (q + 2) = 0 := by rw [hY4] at hY43; omega
          have := (hdd (q + 2)).2 h'' q; simpa [κd, n2] using this
  · have hd1 : G.d0 = 1 := by rw [hY4] at hY43; omega
    have hall : ∀ i, G.dd i = 0 ∧ G.ee i = 0 := by
      intro i
      have := (hdd i).1
      have := (hee i).1
      have hsi : ∑ i, G.ee i = G.ee i + G.ee (i + 1) + G.ee (i + 2) := sum3 _ i
      have hsi' : ∑ i, G.dd i = G.dd i + G.dd (i + 1) + G.dd (i + 2) := sum3 _ i
      have := (hee (i + 1)).1
      have := (hee (i + 2)).1
      have := (hdd (i + 1)).1
      have := (hdd (i + 2)).1
      rw [hY4] at hY43
      constructor <;> omega
    fin_cases k
    · have := (hdd q).2 (hall q).1 q; simpa [κd] using this
    · have := (hee (q + 1)).2 (hall (q + 1)).2 q; simpa [κe, n1] using this
    · have := (hee q).2 (hall q).2 q; simpa [κe] using this

end GridData

lemma isTranslate_symm {p : ℕ} [Fact p.Prime] {X Y : Finset (ZMod p)} (h : IsTranslate X Y) :
    IsTranslate Y X := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨-t, ?_⟩
  rw [Finset.image_image]
  conv_lhs => rw [← Finset.image_id (s := Y)]
  congr 1; funext y; simp

lemma delta_one {p : ℕ} [Fact p.Prime] {r : ℤ} {X Y Z : Finset (ZMod p)} (hr : 0 ≤ r)
    (h : IsTranslate X Y ∨ IsTranslate X Z) : delta r X Y Z = 1 := by
  unfold delta; rw [if_pos (Or.inl ⟨hr, h⟩)]

lemma delta_one' {p : ℕ} [Fact p.Prime] {r : ℤ} {X Y Z : Finset (ZMod p)} (hr : 2 ≤ r)
    (h : IsTranslate Y Z) (hY : (Y.card : ℤ) = r + 4) (hZ : (Z.card : ℤ) = r + 4) :
    delta r X Y Z = 1 := by
  unfold delta; rw [if_pos (Or.inr ⟨hr, h, hY, hZ⟩)]

namespace GridData

variable {p : ℕ} [Fact p.Prime] (G : GridData p)

/-- the first translate correction -/
lemma adm_trans {i i' : Fin 3} (hii : i ≠ i') (hT : IsTranslate (G.Y i) (G.Y i')) :
    G.r + 4 ≤ (G.Y i).card := by
  obtain ⟨-, -, -, -, h0, h1, h2⟩ := G.adm
  have hr : 0 ≤ trioR (G.Y 0) (G.Y 1) (G.Y 2) := by have := G.r2; linarith
  fin_cases i <;> fin_cases i' <;> simp at hii hT ⊢
  · rw [delta_one hr (Or.inl hT)] at h0; simp only [r]; linarith
  · rw [delta_one hr (Or.inr hT)] at h0; simp only [r]; linarith
  · rw [delta_one hr (Or.inl hT)] at h1; simp only [r]; linarith
  · rw [delta_one hr (Or.inr hT)] at h1; simp only [r]; linarith
  · rw [delta_one hr (Or.inl hT)] at h2; simp only [r]; linarith
  · rw [delta_one hr (Or.inr hT)] at h2; simp only [r]; linarith

/-- the second translate correction -/
lemma adm_pair {i i' j : Fin 3} (d1 : i ≠ i') (d2 : i' ≠ j) (d3 : i ≠ j)
    (hT : IsTranslate (G.Y i) (G.Y i')) (hs : ((G.Y i).card : ℤ) = G.r + 4)
    (hs' : ((G.Y i').card : ℤ) = G.r + 4) : G.r + 4 ≤ (G.Y j).card := by
  obtain ⟨-, -, -, -, h0, h1, h2⟩ := G.adm
  have hr := G.r2
  have hT' := isTranslate_symm hT
  simp only [r] at hs hs' ⊢
  fin_cases i <;> fin_cases i' <;> fin_cases j <;> simp at d1 d2 d3 hT hT' hs hs' ⊢
  · rw [delta_one' hr hT hs hs'] at h2; linarith
  · rw [delta_one' hr hT hs hs'] at h1; linarith
  · rw [delta_one' hr hT' hs' hs] at h2; linarith
  · rw [delta_one' hr hT hs hs'] at h0; linarith
  · rw [delta_one' hr hT' hs' hs] at h1; linarith
  · rw [delta_one' hr hT' hs' hs] at h0; linarith

/-- without holes the lifts are integer intervals -/
lemma L_eq (hm0 : ∀ q k, G.hm q k = 0) (hp0 : ∀ q k, G.hp q k = 0) (q k : Fin 3) :
    G.L q k = Finset.Icc (G.S q k) (G.E q k) := by
  have h1 := hm0 q k
  have h2 := hp0 q k
  simp only [S, E, h1, h2, Nat.cast_zero, add_zero, sub_zero]
  ext z
  simp only [Finset.mem_Icc]
  refine ⟨fun hz => ⟨G.lo_le q k hz, G.le_hi q k hz⟩, fun ⟨a, b⟩ => ?_⟩
  by_contra hz
  rcases le_total z (G.c k) with c1 | c1
  · have : 0 < holes (G.L q k) (G.lo q k) (G.c k) := Finset.card_pos.2
      ⟨z, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨a, c1⟩, hz⟩⟩
    simp only [hm] at h1; omega
  · have : 0 < holes (G.L q k) (G.c k) (G.hi q k) := Finset.card_pos.2
      ⟨z, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨c1, b⟩, hz⟩⟩
    simp only [hp] at h2; omega

/-- rows with equal effective ends up to one shift are translates -/
lemma translate_of_rows (hm0 : ∀ q k, G.hm q k = 0) (hp0 : ∀ q k, G.hp q k = 0) {i i' : Fin 3}
    (Δ : ℤ) (hS : ∀ k, G.S i k = G.S i' k + Δ) (hE : ∀ k, G.E i k = G.E i' k + Δ) :
    IsTranslate (G.Y i) (G.Y i') := by
  classical
  refine ⟨(Δ : ZMod p), ?_⟩
  ext a
  simp only [Finset.mem_image]
  constructor
  · intro ha
    obtain ⟨k, z, hz, rfl⟩ := G.onto i a ha
    rw [G.L_eq hm0 hp0, Finset.mem_Icc, hS, hE] at hz
    refine ⟨((z - Δ : ℤ) : ZMod p), G.mem i' k _ ?_, by push_cast; ring⟩
    rw [G.L_eq hm0 hp0, Finset.mem_Icc]; constructor <;> linarith [hz.1, hz.2]
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨k, z, hz, rfl⟩ := G.onto i' b hb
    rw [G.L_eq hm0 hp0, Finset.mem_Icc] at hz
    refine G.mem i k (z + Δ) ?_ |> fun h => by push_cast at h; exact h
    rw [G.L_eq hm0 hp0, Finset.mem_Icc, hS, hE]; constructor <;> linarith [hz.1, hz.2]

end GridData

theorem third3 : ∀ x y : Fin 3, x ≠ y → ∃ z, z ≠ x ∧ z ≠ y ∧ ∀ w, w = x ∨ w = y ∨ w = z := by decide

lemma sum3_perm {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) : f 0 + f 1 + f 2 = f i + f j + f k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> abel

/-- case (I) of the table: one `d` is one, all `e` vanish, sizes `R, R, R` up to `2` -/
lemma rows_I {d0 a0 a1 a2 b0 b1 b2 y0 y1 y2 t0 t1 t2 C R : ℤ} (hd : 0 ≤ d0) (ha0 : 0 ≤ a0)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2)
    (hY : 3 * d0 + (a0 + a1 + a2) + 2 * (b0 + b1 + b2) = 1) (hy0 : R ≤ y0) (hy1 : R ≤ y1)
    (hy2 : R ≤ y2) (hs : y0 + y1 + y2 ≤ 3 * R + 2) (c0 : y0 + a0 - b0 - 3 * t0 = C)
    (c1 : y1 + a1 - b1 - 3 * t1 = C) (c2 : y2 + a2 - b2 - 3 * t2 = C) :
    (a0 = a1 ∧ b0 = b1 ∧ y0 = y1) ∨ (a1 = a2 ∧ b1 = b2 ∧ y1 = y2) ∨ (a0 = a2 ∧ b0 = b2 ∧ y0 = y2) := by
  have hb : b0 = 0 ∧ b1 = 0 ∧ b2 = 0 := by omega
  obtain ⟨e0, e1, e2⟩ := hb
  subst e0 e1 e2
  have : (a0 = 1 ∧ a1 = 0 ∧ a2 = 0) ∨ (a0 = 0 ∧ a1 = 1 ∧ a2 = 0) ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 1) := by
    omega
  rcases this with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> subst h0 h1 h2
  · right; left; refine ⟨rfl, rfl, ?_⟩; omega
  · right; right; refine ⟨rfl, rfl, ?_⟩; omega
  · left; refine ⟨rfl, rfl, ?_⟩; omega

/-- case (II): all sizes equal, `3 d₀ + Σ d + 2 Σ e = 3`, `d − e` constant mod `3` -/
lemma rows_II {d0 a0 a1 a2 b0 b1 b2 t0 t1 t2 C : ℤ} (hd : 0 ≤ d0) (ha0 : 0 ≤ a0)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2)
    (hY : 3 * d0 + (a0 + a1 + a2) + 2 * (b0 + b1 + b2) = 3) (c0 : a0 - b0 - 3 * t0 = C)
    (c1 : a1 - b1 - 3 * t1 = C) (c2 : a2 - b2 - 3 * t2 = C) :
    (a0 = a1 ∧ b0 = b1) ∨ (a1 = a2 ∧ b1 = b2) ∨ (a0 = a2 ∧ b0 = b2) := by
  rcases (show d0 = 1 ∨ d0 = 0 by omega) with h | h
  · subst h; left; omega
  · subst h
    rcases (show (b0 + b1 + b2 = 0) ∨ (b0 + b1 + b2 = 1) by omega) with hb | hb
    · have : b0 = 0 ∧ b1 = 0 ∧ b2 = 0 := by omega
      obtain ⟨e0, e1, e2⟩ := this
      subst e0 e1 e2
      have : a0 ≤ 3 ∧ a1 ≤ 3 ∧ a2 ≤ 3 := by omega
      obtain ⟨l0, l1, l2⟩ := this
      interval_cases a0 <;> interval_cases a1 <;> omega
    · have : a0 + a1 + a2 = 1 := by omega
      have : (b0 = 1 ∧ b1 = 0 ∧ b2 = 0) ∨ (b0 = 0 ∧ b1 = 1 ∧ b2 = 0) ∨ (b0 = 0 ∧ b1 = 0 ∧ b2 = 1) := by
        omega
      rcases this with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> subst h0 h1 h2 <;>
      · have : (a0 = 1 ∧ a1 = 0 ∧ a2 = 0) ∨ (a0 = 0 ∧ a1 = 1 ∧ a2 = 0) ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 1) := by
          omega
        rcases this with ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ <;> subst g0 g1 g2 <;> omega

/-- case (III): all sizes equal, one `d` and one `ρ` equal to one, all `e` vanish -/
lemma rows_III {d0 a0 a1 a2 b0 b1 b2 f0 f1 f2 t0 t1 t2 C : ℤ} (hd : 0 ≤ d0) (ha0 : 0 ≤ a0)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hf0 : 0 ≤ f0)
    (hf1 : 0 ≤ f1) (hf2 : 0 ≤ f2) (hf : f0 + f1 + f2 = 1)
    (hY : 3 * d0 + (a0 + a1 + a2) + 2 * (b0 + b1 + b2) = 1) (c0 : -f0 + a0 - b0 - 3 * t0 = C)
    (c1 : -f1 + a1 - b1 - 3 * t1 = C) (c2 : -f2 + a2 - b2 - 3 * t2 = C) :
    (a0 = a1 ∧ b0 = b1 ∧ f0 = f1) ∨ (a1 = a2 ∧ b1 = b2 ∧ f1 = f2) ∨ (a0 = a2 ∧ b0 = b2 ∧ f0 = f2) := by
  have : b0 = 0 ∧ b1 = 0 ∧ b2 = 0 := by omega
  obtain ⟨e0, e1, e2⟩ := this
  subst e0 e1 e2
  have : (a0 = 1 ∧ a1 = 0 ∧ a2 = 0) ∨ (a0 = 0 ∧ a1 = 1 ∧ a2 = 0) ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 1) := by
    omega
  have h' : (f0 = 1 ∧ f1 = 0 ∧ f2 = 0) ∨ (f0 = 0 ∧ f1 = 1 ∧ f2 = 0) ∨ (f0 = 0 ∧ f1 = 0 ∧ f2 = 1) := by
    omega
  rcases this with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> subst h0 h1 h2 <;>
    rcases h' with ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ | ⟨g0, g1, g2⟩ <;> subst g0 g1 g2 <;> omega

lemma parity_arith {Y4 p M : ℤ} (h : Y4 = 3 * p + 12 - 4 * M) (hodd : p % 2 = 1) (h0 : 0 ≤ Y4)
    (h3 : Y4 ≤ 3) : Y4 = 1 ∨ Y4 = 3 := by omega

lemma corr_arith {yi yj yk R M r : ℤ} (hR : R = r + 3) (hs : M = yi + yj + yk) (hle : M ≤ 3 * R + 2)
    (hyk : R ≤ yk) (hyy : yi = yj) (t1 : r + 4 ≤ yi) (t2 : yi = r + 4 → r + 4 ≤ yk) : False := by
  omega

namespace GridData

variable {p : ℕ} [Fact p.Prime] (G : GridData p)

lemma S_row0 (i : Fin 3) : G.S i 0 - G.S i 2 = G.dd i + G.ε * p + 1 - ∑ q, G.S q 2 := by
  rw [sum3 _ i]; simp only [dd]; ring
lemma S_row1 (i : Fin 3) : G.S i 1 - G.S i 2 = ∑ q, G.S q 1 - G.ε * p - 1 - G.ee i := by
  rw [sum3 (fun q => G.S q 1) i]; simp only [ee]; ring
lemma E_row0 (i : Fin 3) : G.E i 0 - G.E i 1 = G.ff i + 1 + ∑ q, G.E q 0 := by
  rw [sum3 (fun q => G.E q 0) i]; simp only [ff]; ring
lemma E_row2 (i : Fin 3) : G.E i 2 - G.E i 1 = G.gg i + p + 1 + ∑ q, G.E q 2 := by
  rw [sum3 (fun q => G.E q 2) i]; simp only [gg]; ring

lemma E_rows_pos (h : ∀ κ : Fin 3 → Fin 3, Function.Bijective κ → G.sl κ = 0) (i : Fin 3) :
    G.E i 0 - G.E i 1 = G.E 0 0 - G.E 0 1 ∧ G.E i 2 - G.E i 1 = G.E 0 2 - G.E 0 1 := by
  have z : ∀ κ : Fin 3 → Fin 3, Function.Bijective κ → G.E 0 (κ 0) + G.E 1 (κ 1) + G.E 2 (κ 2) = p - 1 :=
    fun κ hκ => by have := h κ hκ; simp only [sl, Fin.sum_univ_three] at this; linarith
  have a1 := z ![0, 1, 2] (by decide)
  have a2 := z ![0, 2, 1] (by decide)
  have a3 := z ![1, 0, 2] (by decide)
  have a4 := z ![1, 2, 0] (by decide)
  have a5 := z ![2, 0, 1] (by decide)
  have a6 := z ![2, 1, 0] (by decide)
  simp at a1 a2 a3 a4 a5 a6
  fin_cases i <;> simp <;> constructor <;> linarith

/-- the two rows `i ≠ j` agree: equal slacks and sizes -/
def Agree (i j : Fin 3) : Prop :=
  i ≠ j ∧ G.dd i = G.dd j ∧ G.ee i = G.ee j ∧ ((G.Y i).card : ℤ) = (G.Y j).card ∧
    (G.ε = -1 → G.ff i = G.ff j ∧ G.gg i = G.gg j)

/-- agreeing rows give a contradiction with the corrections -/
lemma false_of_agree {i j : Fin 3} (hA : G.Agree i j) (hMt : G.Mt ≤ 3 * (G.r + 3) + 2) : False := by
  classical
  obtain ⟨hij, hd, he, hy', hff⟩ := hA
  obtain ⟨hm0, hp0, hY43, u1, u2⟩ := G.noholes
  have hcard : ∀ i, ((G.Y i).card : ℤ) = G.E i 0 + G.E i 1 + G.E i 2 - G.S i 0 - G.S i 1 - G.S i 2 + 3 :=
    fun i => by rw [G.card_Y, Fin.sum_univ_three]; ring
  have hSd : ∀ k, G.S i k = G.S j k + (G.S i 2 - G.S j 2) := by
    intro k
    fin_cases k
    · have := G.S_row0 i; have := G.S_row0 j; simp only [Fin.zero_eta]; linarith
    · have := G.S_row1 i; have := G.S_row1 j; simp only [Fin.mk_one]; linarith
    · simp
  have hEd : ∀ k, G.E i k = G.E j k + (G.E i 1 - G.E j 1) := by
    intro k
    rcases G.hε with h1 | h1
    · have wi := G.E_rows_pos (u1 h1) i
      have wj := G.E_rows_pos (u1 h1) j
      fin_cases k
      · simp only [Fin.zero_eta]; linarith [wi.1, wj.1]
      · simp
      · simp only [Fin.reduceFinMk]; linarith [wi.2, wj.2]
    · obtain ⟨f1, g1⟩ := hff h1
      fin_cases k
      · have := G.E_row0 i; have := G.E_row0 j; simp only [Fin.zero_eta]; linarith
      · simp
      · have := G.E_row2 i; have := G.E_row2 j; simp only [Fin.reduceFinMk]; linarith
  have hΔ : G.E i 1 - G.E j 1 = G.S i 2 - G.S j 2 := by
    have := hcard i
    have := hcard j
    have := hSd 0
    have := hSd 1
    have := hEd 0
    have := hEd 2
    linarith
  have hT := G.translate_of_rows hm0 hp0 (G.S i 2 - G.S j 2) hSd (fun k => by rw [hEd k, hΔ])
  obtain ⟨k, hki, hkj, -⟩ := third3 i j hij
  have hsumY : G.Mt = ((G.Y i).card : ℤ) + (G.Y j).card + (G.Y k).card := by
    simp only [Mt, Fin.sum_univ_three]
    exact sum3_perm (fun q => ((G.Y q).card : ℤ)) hij hkj.symm hki.symm
  exact corr_arith rfl hsumY hMt (G.size_ge k) hy' (G.adm_trans hij hT)
    (fun hs => G.adm_pair hij hkj.symm hki.symm hT hs (by rw [← hy', hs]))

/-- **Prop. C8, finite form**: the grid data do not exist -/
theorem false (G : GridData p) : False := by
  classical
  obtain ⟨hm0, hp0, hY43, u1, u2⟩ := G.noholes
  have hcard : ∀ i, ((G.Y i).card : ℤ) = G.E i 0 + G.E i 1 + G.E i 2 - G.S i 0 - G.S i 1 - G.S i 2 + 3 :=
    fun i => by rw [G.card_Y, Fin.sum_univ_three]; ring
  have hMr := G.Mt_r
  have hMt : G.Mt = ((G.Y 0).card : ℤ) + (G.Y 1).card + (G.Y 2).card := by
    simp only [Mt, Fin.sum_univ_three]
  have hodd := p_odd G
  have hy := G.size_ge
  have hdd := fun i => (G.dd_nonneg i).1
  have hee := fun i => (G.ee_nonneg i).1
  have hd0 := G.d0_nonneg.1
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at hY43
  -- the constant of the size formula
  have hC : ∀ i, ((G.Y i).card : ℤ) + G.dd i - G.ee i - 3 * (G.E i 1 - G.S i 2) =
      (G.E i 0 - G.E i 1) + (G.E i 2 - G.E i 1) + 3 + ∑ q, G.S q 2 - ∑ q, G.S q 1 := by
    intro i
    have s0 := G.S_row0 i
    have s1 := G.S_row1 i
    rw [hcard i]; linarith
  rcases G.hε with he | he
  · -- `ε = 1`: the upper slacks vanish
    have hrows := G.E_rows_pos (u1 he)
    have hC' : ∀ i, ((G.Y i).card : ℤ) + G.dd i - G.ee i - 3 * (G.E i 1 - G.S i 2) =
        (G.E 0 0 - G.E 0 1) + (G.E 0 2 - G.E 0 1) + 3 + ∑ q, G.S q 2 - ∑ q, G.S q 1 := by
      intro i; rw [hC i, (hrows i).1, (hrows i).2]
    have ht := G.table (6 * ((p : ℤ) - 1) - 2 * ∑ q, ∑ k, G.E q k) (by simp [he])
    rw [← G.X2_pos_eq he] at ht
    have b := u1 he
    rw [b _ (by decide), b _ (by decide), b _ (by decide), b _ (by decide), b _ (by decide),
      b _ (by decide), Fin.sum_univ_three, Fin.sum_univ_three] at ht
    set Y4 := 3 * G.d0 + (G.dd 0 + G.dd 1 + G.dd 2) + 2 * (G.ee 0 + G.ee 1 + G.ee 2)
    have hY4 : Y4 = 3 * p + 12 - 4 * G.Mt := by linarith
    have Y40 : 0 ≤ Y4 := by
      have := hdd 0; have := hdd 1; have := hdd 2; have := hee 0; have := hee 1; have := hee 2
      linarith
    rcases parity_arith hY4 hodd Y40 hY43 with h1 | h3
    · -- case (I)
      have hM : G.Mt ≤ 3 * (G.r + 3) + 2 := by linarith
      rcases rows_I hd0 (hdd 0) (hdd 1) (hdd 2) (hee 0) (hee 1) (hee 2) h1 (hy 0) (hy 1) (hy 2)
        (by linarith) (hC' 0) (hC' 1) (hC' 2) with ⟨a, b', c⟩ | ⟨a, b', c⟩ | ⟨a, b', c⟩
      · exact G.false_of_agree ⟨by decide, a, b', c, fun h => by rw [he] at h; norm_num at h⟩ hM
      · exact G.false_of_agree ⟨by decide, a, b', c, fun h => by rw [he] at h; norm_num at h⟩ hM
      · exact G.false_of_agree ⟨by decide, a, b', c, fun h => by rw [he] at h; norm_num at h⟩ hM
    · -- case (II): all sizes equal
      have hM : G.Mt = 3 * (G.r + 3) := by linarith
      have e0 : ((G.Y 0).card : ℤ) = G.r + 3 := by linarith [hy 0, hy 1, hy 2]
      have e1 : ((G.Y 1).card : ℤ) = G.r + 3 := by linarith [hy 0, hy 1, hy 2]
      have e2 : ((G.Y 2).card : ℤ) = G.r + 3 := by linarith [hy 0, hy 1, hy 2]
      have c0 := hC' 0
      have c1 := hC' 1
      have c2 := hC' 2
      rw [e0] at c0
      rw [e1] at c1
      rw [e2] at c2
      rcases rows_II (C := (G.E 0 0 - G.E 0 1) + (G.E 0 2 - G.E 0 1) + 3 + ∑ q, G.S q 2 -
          ∑ q, G.S q 1 - (G.r + 3)) hd0 (hdd 0) (hdd 1) (hdd 2) (hee 0) (hee 1) (hee 2) h3
          (t0 := G.E 0 1 - G.S 0 2) (t1 := G.E 1 1 - G.S 1 2) (t2 := G.E 2 1 - G.S 2 2)
          (by linarith) (by linarith) (by linarith) with ⟨a, b'⟩ | ⟨a, b'⟩ | ⟨a, b'⟩
      · exact G.false_of_agree ⟨by decide, a, b', by rw [e0, e1],
          fun h => by rw [he] at h; norm_num at h⟩ (by rw [hM]; linarith)
      · exact G.false_of_agree ⟨by decide, a, b', by rw [e1, e2],
          fun h => by rw [he] at h; norm_num at h⟩ (by rw [hM]; linarith)
      · exact G.false_of_agree ⟨by decide, a, b', by rw [e0, e2],
          fun h => by rw [he] at h; norm_num at h⟩ (by rw [hM]; linarith)
  · -- `ε = −1`
    have hf := fun i => (G.ff_nonneg he i).1
    have hg := fun i => (G.gg_nonneg he i).1
    have hX := u2 he
    rw [Fin.sum_univ_three] at hX
    have ht := G.table (-3 * (p : ℤ) - 6 - 2 * ∑ q, ∑ k, G.E q k) (by simp [he])
    rw [← G.X2_neg_eq, u2 he, Fin.sum_univ_three, Fin.sum_univ_three] at ht
    set Y4 := 3 * G.d0 + (G.dd 0 + G.dd 1 + G.dd 2) + 2 * (G.ee 0 + G.ee 1 + G.ee 2)
    have Y40 : 0 ≤ Y4 := by
      have := hdd 0; have := hdd 1; have := hdd 2; have := hee 0; have := hee 1; have := hee 2
      linarith
    have h4 := G.four_Mt
    have hY41 : Y4 = 1 := by
      have := parity_arith (Y4 := Y4 + 2) (M := G.Mt) (by linarith) hodd (by linarith) (by
        have := G.four_Mt; linarith)
      rcases this with h | h <;> linarith
    have hM : G.Mt = 3 * (G.r + 3) := by linarith
    have e0 : ((G.Y 0).card : ℤ) = G.r + 3 := by linarith [hy 0, hy 1, hy 2]
    have e1 : ((G.Y 1).card : ℤ) = G.r + 3 := by linarith [hy 0, hy 1, hy 2]
    have e2 : ((G.Y 2).card : ℤ) = G.r + 3 := by linarith [hy 0, hy 1, hy 2]
    have hCn : ∀ i, -(G.ff i + G.gg i) + G.dd i - G.ee i - 3 * (G.E i 1 - G.S i 2) =
        2 + ∑ q, G.E q 0 + p + ∑ q, G.E q 2 + 3 + ∑ q, G.S q 2 - ∑ q, G.S q 1 - (G.r + 3) := by
      intro i
      have := hC i
      have h0 := G.E_row0 i
      have h2 := G.E_row2 i
      have ei : ((G.Y i).card : ℤ) = G.r + 3 := by
        fin_cases i
        · exact e0
        · exact e1
        · exact e2
      linarith
    have hfg : ∀ i, 0 ≤ G.ff i + G.gg i := fun i => by linarith [hf i, hg i]
    rcases rows_III hd0 (hdd 0) (hdd 1) (hdd 2) (hee 0) (hee 1) (hee 2) (hfg 0) (hfg 1) (hfg 2)
      (by linarith) hY41 (hCn 0) (hCn 1) (hCn 2) with ⟨a, b', c⟩ | ⟨a, b', c⟩ | ⟨a, b', c⟩
    · exact G.false_of_agree ⟨by decide, a, b', by rw [e0, e1], fun _ => by
        constructor <;> linarith [hf 0, hf 1, hf 2, hg 0, hg 1, hg 2]⟩ (by rw [hM]; linarith)
    · exact G.false_of_agree ⟨by decide, a, b', by rw [e1, e2], fun _ => by
        constructor <;> linarith [hf 0, hf 1, hf 2, hg 0, hg 1, hg 2]⟩ (by rw [hM]; linarith)
    · exact G.false_of_agree ⟨by decide, a, b', by rw [e0, e2], fun _ => by
        constructor <;> linarith [hf 0, hf 1, hf 2, hg 0, hg 1, hg 2]⟩ (by rw [hM]; linarith)

end GridData

end BridgePlan.Contact
