import P.Bridge.HalfA.Endpoint2
import P.Bridge.HalfA.Endpoint6

-- ===== StripOutlier =====

/-!
# ENDPOINT (E6), I8 with `h = k = 3`: a strip outlier is impossible (TIPS l.78–83)

Indices: a candidate `t` of a list `S_XZ` is `3i`, `i ∈ [0, m]`, `m = D_XZ/3`; `lostI C m` are the lost
indices. Sides `X = 0`, `Y = 1`, `Z = 2`: `m = D₁/3`, `n = D₂/3`, `l = D₀/3`; budgets
`B_X = n + m + 2 − E₀`, `B_Y = n + l + 2 − E₁`, `B_Z = l + m + 2 − E₂` pay the lost indices. A strip
outlier `q − 3s ∈ S₁` (`0 ≤ s ≤ m`) gives: the repaired pairing loses `m` indices of `X, Z`; the low and
high matchings of `Y` lose `min(l, s) + 1` and `min(l, m − s) + 1`; the equality case confines the
losses; then `DenseNum.strip`.
-/

open Finset

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p}

/-- Lost indices `i ∈ [0, a]` of a candidate list `C`: `3i ∉ C`. -/
def lostI (C : Finset ℤ) (a : ℤ) : Finset ℤ := (Icc 0 a).filter (fun i => 3 * i ∉ C)

theorem card_le_lost {C : Finset ℤ} {a : ℤ} (ha : 0 ≤ a) (hC : ∀ t ∈ C, ∃ i, 0 ≤ i ∧ i ≤ a ∧ t = 3 * i) :
    (C.card : ℤ) ≤ a + 1 - (lostI C a).card := by
  have hsub : C ⊆ ((Icc 0 a).filter (fun i => 3 * i ∈ C)).image (fun i => 3 * i) := by
    intro t ht; obtain ⟨i, h0, h1, rfl⟩ := hC t ht
    exact mem_image.2 ⟨i, mem_filter.2 ⟨mem_Icc.2 ⟨h0, h1⟩, ht⟩, rfl⟩
  have h1 := (card_le_card hsub).trans card_image_le
  have h2 : (((Icc 0 a).filter (fun i => 3 * i ∈ C)).card : ℤ) + (lostI C a).card = (Icc 0 a).card := by
    unfold lostI; exact_mod_cast card_filter_add_card_filter_not _
  have h3 : ((Icc 0 a).card : ℤ) = a + 1 := by rw [Int.card_Icc]; omega
  have h1' : (C.card : ℤ) ≤ ((Icc 0 a).filter (fun i => 3 * i ∈ C)).card := by exact_mod_cast h1
  omega

theorem mem_lostI {C : Finset ℤ} {a i : ℤ} : i ∈ lostI C a ↔ (0 ≤ i ∧ i ≤ a) ∧ 3 * i ∉ C := by
  unfold lostI; simp only [mem_filter, mem_Icc]

/-- Candidates are `3i`, `i ∈ [0, D/3]`, when the low points through `N ≥ D` are multiples of `3`. -/
theorem chS_three (Z : Fin 3) {D N : ℤ} (hDN : D ≤ N) (hlo : ∀ j, ∀ x ∈ c.S j, x ≤ N → 3 ∣ x) :
    ∀ t ∈ c.chS Z D, ∃ i, 0 ≤ i ∧ i ≤ D / 3 ∧ t = 3 * i := by
  intro t ht
  simp only [chS, mem_filter, mem_Icc] at ht
  obtain ⟨i, rfl⟩ := hlo Z t ht.2.1 (by omega)
  exact ⟨i, by omega, by omega, rfl⟩

theorem mem_chS {Z : Fin 3} {D t : ℤ} : t ∈ c.chS Z D ↔ (0 ≤ t ∧ t ≤ D) ∧ t ∈ c.S Z ∧ D - t ∈ c.V Z := by
  unfold chS; simp only [mem_filter, mem_Icc]

theorem rot_chS (Z : Fin 3) (D : ℤ) : c.rot.chS Z D = c.chS (Z + 1) D := rfl

/-- Budget of side `0`: `E₀ ≤ (m + 1 − lost) + (n + 1 − lost)`. -/
theorem budget0 {N : ℤ} (hD1 : 0 ≤ c.D 1) (hD2 : 0 ≤ c.D 2) (hN1 : c.D 1 ≤ N) (hN2 : c.D 2 ≤ N)
    (hq : c.D 1 + c.D 2 < c.q) (hq' : c.D 1 + c.D 2 < c.q') (hlo : ∀ j, ∀ x ∈ c.S j, x ≤ N → 3 ∣ x) :
    c.E 0 ≤ (c.D 1 / 3 + 1 - (lostI (c.chS 2 (c.D 1)) (c.D 1 / 3)).card) +
      (c.D 2 / 3 + 1 - (lostI (c.chS 1 (c.D 2)) (c.D 2 / 3)).card) := by
  have h := c.charge_two0 hD1 hD2 hq hq'
  have a := card_le_lost (by omega) (c.chS_three 2 hN1 hlo)
  have b := card_le_lost (by omega) (c.chS_three 1 hN2 hlo)
  linarith

/-- Budgets of all three sides. -/
theorem budgets {N : ℤ} (hD : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ N) (hq : 2 * N < c.q) (hq' : 2 * N < c.q')
    (hlo : ∀ j, ∀ x ∈ c.S j, x ≤ N → 3 ∣ x) :
    c.E 0 ≤ (c.D 1 / 3 + 1 - (lostI (c.chS 2 (c.D 1)) (c.D 1 / 3)).card) +
      (c.D 2 / 3 + 1 - (lostI (c.chS 1 (c.D 2)) (c.D 2 / 3)).card) ∧
    c.E 1 ≤ (c.D 2 / 3 + 1 - (lostI (c.chS 0 (c.D 2)) (c.D 2 / 3)).card) +
      (c.D 0 / 3 + 1 - (lostI (c.chS 2 (c.D 0)) (c.D 0 / 3)).card) ∧
    c.E 2 ≤ (c.D 0 / 3 + 1 - (lostI (c.chS 1 (c.D 0)) (c.D 0 / 3)).card) +
      (c.D 1 / 3 + 1 - (lostI (c.chS 0 (c.D 1)) (c.D 1 / 3)).card) := by
  have key : ∀ c' : LiftCfg p, (∀ i, 0 ≤ c'.D i ∧ c'.D i ≤ N) → c'.q = c.q → c'.q' = c.q' →
      (∀ j, ∀ x ∈ c'.S j, x ≤ N → 3 ∣ x) →
      c'.E 0 ≤ (c'.D 1 / 3 + 1 - (lostI (c'.chS 2 (c'.D 1)) (c'.D 1 / 3)).card) +
        (c'.D 2 / 3 + 1 - (lostI (c'.chS 1 (c'.D 2)) (c'.D 2 / 3)).card) := by
    intro c' hD' hqq hqq' hlo'
    have := hD' 1; have := hD' 2
    exact c'.budget0 (hD' 1).1 (hD' 2).1 (hD' 1).2 (hD' 2).2 (by rw [hqq]; omega) (by rw [hqq']; omega) hlo'
  refine ⟨key c hD rfl rfl hlo, ?_, ?_⟩
  · have := key c.rot (fun i => by rw [rot_D]; exact hD _) rfl (rot_q' c) (fun i => hlo (i + 1))
    simp only [rot_E, rot_D, rot_chS] at this
    exact this
  · have := key c.rot.rot (fun i => by rw [rot_D, rot_D]; exact hD _) rfl (by rw [rot_q', rot_q'])
      (fun i => hlo (i + 1 + 1))
    simp only [rot_E, rot_D, rot_chS] at this
    exact this

/-- Low triple: `a ∈ S₂`, `b ∈ S₀`, `q − (a + b) ∈ S₁` is impossible. -/
theorem low_triple {a b : ℤ} (ha : a ∈ c.S 2) (hb : b ∈ c.S 0) (hy : c.q - (a + b) ∈ c.S 1) : False :=
  c.avoid b hb _ hy a ha (by rw [show b + (c.q - (a + b)) + a - c.q = 0 by ring]; exact dvd_zero _)

/-- High triple: `x ∈ S₀`, `y ∈ S₁`, `z ∈ S₂` with `x + y + z = q + p` is impossible. -/
theorem high_triple {x y z : ℤ} (hx : x ∈ c.S 0) (hy : y ∈ c.S 1) (hz : z ∈ c.S 2) (h : x + y + z = c.q + p) :
    False := c.avoid x hx y hy z hz (by rw [show x + y + z - c.q = (p : ℤ) by omega])

/-- **The repaired pairing** (TIPS l.80): a strip outlier `q − 3s ∈ S₁`, `0 < s < m = D₁/3`, loses at least
`m` indices of the lists `S_XZ = chS 2 D₁`, `S_ZX = chS 0 D₁`. -/
theorem strip_pairing {s : ℤ} (h31 : 3 ∣ c.D 1) (hs : 0 < s) (hsm : s < c.D 1 / 3)
    (hy : c.q - 3 * s ∈ c.S 1) :
    c.D 1 / 3 ≤ ((lostI (c.chS 2 (c.D 1)) (c.D 1 / 3)).card : ℤ) + (lostI (c.chS 0 (c.D 1)) (c.D 1 / 3)).card := by
  set m := c.D 1 / 3 with hm
  have hD1 : c.D 1 = 3 * m := by omega
  have hDE := c.D_eq 1
  set A := lostI (c.chS 2 (c.D 1)) m
  set B := lostI (c.chS 0 (c.D 1)) m
  have hcov : Ico 0 m ⊆ A ∪ B.image (DenseNum.pair m s) := by
    intro t ht
    rw [mem_Ico] at ht
    by_cases hA : 3 * t ∈ c.chS 2 (c.D 1)
    · apply mem_union_right
      have hin := DenseNum.inside hs hsm ht.1 ht.2
      refine mem_image.2 ⟨DenseNum.pair m s t, mem_lostI.2 ⟨⟨hin.1, hin.2.le⟩, fun hB => ?_⟩,
        DenseNum.involution ht.1 ht.2⟩
      rw [mem_chS] at hA hB
      unfold DenseNum.pair at hB
      split_ifs at hB with hts
      · exact c.low_triple hA.2.1 hB.2.1 (by rw [show 3 * t + 3 * (s - t) = 3 * s by ring]; exact hy)
      · obtain ⟨z, hz, hze⟩ := mem_V.1 hA.2.2
        obtain ⟨x, hx, hxe⟩ := mem_V.1 hB.2.2
        exact c.high_triple hx hy hz (by rw [hDE] at hD1 hze hxe; push_cast at *; linarith)
    · exact mem_union_left _ (mem_lostI.2 ⟨⟨ht.1, ht.2.le⟩, hA⟩)
  have h1 := card_le_card hcov
  have h2 := (card_union_le A (B.image (DenseNum.pair m s))).trans (Nat.add_le_add_left card_image_le _)
  have h3 : ((Ico 0 m).card : ℤ) = m := by rw [Int.card_Ico]; omega
  have : ((Ico 0 m).card : ℤ) ≤ A.card + B.card := by exact_mod_cast h1.trans h2
  omega

/-- **Low matching of `Y`** (TIPS l.80): pairs `(t, s − t)` of the lists `S_YX = chS 0 D₂` (indices `[0, n]`)
and `S_YZ = chS 2 D₀` (indices `[0, l]`). -/
theorem low_matching {s lo hi : ℤ} (hy : c.q - 3 * s ∈ c.S 1) (hlo0 : 0 ≤ lo) (hlo1 : s - c.D 0 / 3 ≤ lo)
    (hhi0 : hi ≤ s) (hhi1 : hi ≤ c.D 2 / 3) :
    hi - lo + 1 ≤ ((lostI (c.chS 0 (c.D 2)) (c.D 2 / 3)).card : ℤ) + (lostI (c.chS 2 (c.D 0)) (c.D 0 / 3)).card := by
  set LX := lostI (c.chS 0 (c.D 2)) (c.D 2 / 3)
  set LZ := lostI (c.chS 2 (c.D 0)) (c.D 0 / 3)
  have hcov : Icc lo hi ⊆ LX ∪ LZ.image (fun j => s - j) := by
    intro t ht
    rw [mem_Icc] at ht
    by_cases hX : 3 * t ∈ c.chS 0 (c.D 2)
    · apply mem_union_right
      refine mem_image.2 ⟨s - t, mem_lostI.2 ⟨⟨by omega, by omega⟩, fun hZ => ?_⟩, by ring⟩
      rw [mem_chS] at hX hZ
      exact c.low_triple hZ.2.1 hX.2.1 (by rw [show 3 * (s - t) + 3 * t = 3 * s by ring]; exact hy)
    · exact mem_union_left _ (mem_lostI.2 ⟨⟨by omega, by omega⟩, hX⟩)
  rcases lt_or_ge hi lo with hlt | hge
  · have : (0 : ℤ) ≤ LX.card + LZ.card := by positivity
    omega
  have h1 := card_le_card hcov
  have h2 := (card_union_le LX (LZ.image (fun j => s - j))).trans (Nat.add_le_add_left card_image_le _)
  have h3 : ((Icc lo hi).card : ℤ) = hi - lo + 1 := by rw [Int.card_Icc]; omega
  have : ((Icc lo hi).card : ℤ) ≤ LX.card + LZ.card := by exact_mod_cast h1.trans h2
  omega

/-- **High matching of `Y`** (TIPS l.80): pairs `(t, σ − t)`, `σ = s + n + l − m`. -/
theorem high_matching {s lo hi : ℤ} (h30 : 3 ∣ c.D 0) (h31 : 3 ∣ c.D 1) (h32 : 3 ∣ c.D 2)
    (hy : c.q - 3 * s ∈ c.S 1) (hlo0 : 0 ≤ lo)
    (hlo1 : s + c.D 2 / 3 + c.D 0 / 3 - c.D 1 / 3 - c.D 0 / 3 ≤ lo)
    (hhi0 : hi ≤ s + c.D 2 / 3 + c.D 0 / 3 - c.D 1 / 3) (hhi1 : hi ≤ c.D 2 / 3) :
    hi - lo + 1 ≤ ((lostI (c.chS 0 (c.D 2)) (c.D 2 / 3)).card : ℤ) + (lostI (c.chS 2 (c.D 0)) (c.D 0 / 3)).card := by
  set σ := s + c.D 2 / 3 + c.D 0 / 3 - c.D 1 / 3
  set LX := lostI (c.chS 0 (c.D 2)) (c.D 2 / 3)
  set LZ := lostI (c.chS 2 (c.D 0)) (c.D 0 / 3)
  have hDE : c.D 1 = c.L 2 + c.L 0 - p := c.D_eq 1
  have hcov : Icc lo hi ⊆ LX ∪ LZ.image (fun j => σ - j) := by
    intro t ht
    rw [mem_Icc] at ht
    by_cases hX : 3 * t ∈ c.chS 0 (c.D 2)
    · apply mem_union_right
      refine mem_image.2 ⟨σ - t, mem_lostI.2 ⟨⟨by omega, by omega⟩, fun hZ => ?_⟩, by ring⟩
      rw [mem_chS] at hX hZ
      obtain ⟨x, hx, hxe⟩ := mem_V.1 hX.2.2
      obtain ⟨z, hz, hze⟩ := mem_V.1 hZ.2.2
      exact c.high_triple hx hy hz (by omega)
    · exact mem_union_left _ (mem_lostI.2 ⟨⟨by omega, by omega⟩, hX⟩)
  rcases lt_or_ge hi lo with hlt | hge
  · have : (0 : ℤ) ≤ LX.card + LZ.card := by positivity
    omega
  have h1 := card_le_card hcov
  have h2 := (card_union_le LX (LZ.image (fun j => σ - j))).trans (Nat.add_le_add_left card_image_le _)
  have h3 : ((Icc lo hi).card : ℤ) = hi - lo + 1 := by rw [Int.card_Icc]; omega
  have : ((Icc lo hi).card : ℤ) ≤ LX.card + LZ.card := by exact_mod_cast h1.trans h2
  omega

/-- **The equality case** (TIPS l.82): with `m = 2s`, `m ≤ n`, `s ≤ l` and `B_Y`'s lost indices at most
`s + 1`, the losses of `S_YX` sit at index `s` only; hence `n ≤ m`, and the low indices `1..s` of `Z` are
missing, so `S_XZ` loses at least `s` indices. -/
theorem strip_tight {s : ℤ} (h30 : 3 ∣ c.D 0) (h31 : 3 ∣ c.D 1) (h32 : 3 ∣ c.D 2)
    (hy : c.q - 3 * s ∈ c.S 1) (hs : 0 < s) (hm : c.D 1 / 3 = 2 * s) (hn : c.D 1 / 3 ≤ c.D 2 / 3)
    (hl : s ≤ c.D 0 / 3)
    (hB : ((lostI (c.chS 0 (c.D 2)) (c.D 2 / 3)).card : ℤ) + (lostI (c.chS 2 (c.D 0)) (c.D 0 / 3)).card ≤ s + 1) :
    c.D 2 / 3 ≤ c.D 1 / 3 ∧ s ≤ ((lostI (c.chS 2 (c.D 1)) (c.D 1 / 3)).card : ℤ) := by
  set LX := lostI (c.chS 0 (c.D 2)) (c.D 2 / 3)
  set LZ := lostI (c.chS 2 (c.D 0)) (c.D 0 / 3)
  set n := c.D 2 / 3
  set l := c.D 0 / 3
  set m := c.D 1 / 3
  have hDE : c.D 1 = c.L 2 + c.L 0 - p := c.D_eq 1
  have split : ∀ (P : ℤ → Prop) [DecidablePred P],
      (LX.card : ℤ) = (LX.filter P).card + (LX.filter (fun t => ¬ P t)).card := fun P _ => by
    exact_mod_cast (card_filter_add_card_filter_not (s := LX) P).symm
  -- low cover: every `t ∈ LX` has `t ≤ s`
  have lowc : Icc 0 s ⊆ LX.filter (· ≤ s) ∪ LZ.image (fun j => s - j) := by
    intro t ht
    rw [mem_Icc] at ht
    by_cases hX : 3 * t ∈ c.chS 0 (c.D 2)
    · apply mem_union_right
      refine mem_image.2 ⟨s - t, mem_lostI.2 ⟨⟨by omega, by omega⟩, fun hZ => ?_⟩, by ring⟩
      rw [mem_chS] at hX hZ
      exact c.low_triple hZ.2.1 hX.2.1 (by rw [show 3 * (s - t) + 3 * t = 3 * s by ring]; exact hy)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_lostI.2 ⟨⟨by omega, by omega⟩, hX⟩, ht.2⟩)
  have lowcard : s + 1 ≤ ((LX.filter (· ≤ s)).card : ℤ) + LZ.card := by
    have h1 := card_le_card lowc
    have h2 := (card_union_le (LX.filter (· ≤ s)) (LZ.image (fun j => s - j))).trans
      (Nat.add_le_add_left card_image_le _)
    have h3 : ((Icc 0 s).card : ℤ) = s + 1 := by rw [Int.card_Icc]; omega
    have : ((Icc 0 s).card : ℤ) ≤ (LX.filter (· ≤ s)).card + LZ.card := by exact_mod_cast h1.trans h2
    omega
  have hle : ∀ t ∈ LX, t ≤ s := by
    have e := split (· ≤ s)
    have : (LX.filter (fun t => ¬ t ≤ s)).card = 0 := by omega
    intro t ht; by_contra hts
    have hpos : 0 < (LX.filter (fun t => ¬ t ≤ s)).card := card_pos.2 ⟨t, mem_filter.2 ⟨ht, hts⟩⟩
    omega
  -- high cover: every `t ∈ LX` has `n − s ≤ t`
  set σ := s + n + l - m
  have highc : Icc (n - s) n ⊆ LX.filter (n - s ≤ ·) ∪ LZ.image (fun j => σ - j) := by
    intro t ht
    rw [mem_Icc] at ht
    by_cases hX : 3 * t ∈ c.chS 0 (c.D 2)
    · apply mem_union_right
      refine mem_image.2 ⟨σ - t, mem_lostI.2 ⟨⟨by omega, by omega⟩, fun hZ => ?_⟩, by ring⟩
      rw [mem_chS] at hX hZ
      obtain ⟨x, hx, hxe⟩ := mem_V.1 hX.2.2
      obtain ⟨z, hz, hze⟩ := mem_V.1 hZ.2.2
      exact c.high_triple hx hy hz (by omega)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_lostI.2 ⟨⟨by omega, by omega⟩, hX⟩, ht.1⟩)
  have highcard : s + 1 ≤ ((LX.filter (n - s ≤ ·)).card : ℤ) + LZ.card := by
    have h1 := card_le_card highc
    have h2 := (card_union_le (LX.filter (n - s ≤ ·)) (LZ.image (fun j => σ - j))).trans
      (Nat.add_le_add_left card_image_le _)
    have h3 : ((Icc (n - s) n).card : ℤ) = s + 1 := by rw [Int.card_Icc]; omega
    have : ((Icc (n - s) n).card : ℤ) ≤ (LX.filter (n - s ≤ ·)).card + LZ.card := by
      exact_mod_cast h1.trans h2
    omega
  have hge : ∀ t ∈ LX, n - s ≤ t := by
    have e := split (n - s ≤ ·)
    have : (LX.filter (fun t => ¬ n - s ≤ t)).card = 0 := by omega
    intro t ht; by_contra hts
    have hpos : 0 < (LX.filter (fun t => ¬ n - s ≤ t)).card := card_pos.2 ⟨t, mem_filter.2 ⟨ht, hts⟩⟩
    omega
  -- index `s` is lost on `S_YX`
  have hsX : s ∈ LX := by
    refine mem_lostI.2 ⟨⟨by omega, by omega⟩, fun h => ?_⟩
    rw [mem_chS] at h
    exact c.low_triple (c.zero_mem 2) h.2.1 (by rw [zero_add]; exact hy)
  have hnm : n ≤ m := by have := hge s hsX; omega
  refine ⟨hnm, ?_⟩
  -- low indices below `s` of `X` are occupied
  have occ : ∀ i, 0 ≤ i → i < s → 3 * i ∈ c.S 0 := by
    intro i hi0 his
    by_contra hni
    have : i ∈ LX := mem_lostI.2 ⟨⟨hi0, by omega⟩, fun h => hni (mem_chS.1 h).2.1⟩
    have := hge i this; omega
  -- low indices `1..s` of `Z` are lost on `S_XZ`
  have hsub : Icc 1 s ⊆ lostI (c.chS 2 (c.D 1)) m := by
    intro j hj
    rw [mem_Icc] at hj
    refine mem_lostI.2 ⟨⟨by omega, by omega⟩, fun h => ?_⟩
    rw [mem_chS] at h
    exact c.low_triple h.2.1 (occ (s - j) (by omega) (by omega))
      (by rw [show 3 * j + 3 * (s - j) = 3 * s by ring]; exact hy)
  have := card_le_card hsub
  have h3 : ((Icc 1 s).card : ℤ) = s := by rw [Int.card_Icc]; omega
  have : ((Icc 1 s).card : ℤ) ≤ (lostI (c.chS 2 (c.D 1)) m).card := by exact_mod_cast this
  omega

/-- **No strip outlier** (TIPS l.78–83): two dense ends of index `3`, a low outlier `q − 3s ∈ S₁` with
`0 ≤ s ≤ m = D₁/3`, labels with `l ≤ n` (`D₀ ≤ D₂`); the size data (`e_X ≥ 0`, `Σ D` odd, some `D ≥ 6`, tied
pairs) give a contradiction. -/
theorem strip_outlier_false {N s : ℤ} (hD : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ N) (hq : 2 * N < c.q)
    (hq' : 2 * N < c.q') (hlo : ∀ j, ∀ x ∈ c.S j, x ≤ N → 3 ∣ x) (h3D : ∀ i, 3 ∣ c.D i)
    (hy : c.q - 3 * s ∈ c.S 1) (hs0 : 0 ≤ s) (hsm : s ≤ c.D 1 / 3) (hnl : c.D 0 ≤ c.D 2)
    (he : ∀ i, 0 ≤ c.ee i) (hodd : (c.D 0 + c.D 1 + c.D 2) % 2 = 1)
    (hlarge : 2 ≤ c.D 1 / 3 ∨ 2 ≤ c.D 2 / 3 ∨ 2 ≤ c.D 0 / 3)
    (htXZ : c.ee 0 = 0 → c.ee 2 = 0 → 2 ≤ c.D 1 / 3) (htYZ : c.ee 1 = 0 → c.ee 2 = 0 → 2 ≤ c.D 0 / 3) :
    False := by
  have h30 := h3D 0; have h31 := h3D 1; have h32 := h3D 2
  have hDE1 : c.D 1 = c.L 2 + c.L 0 - p := c.D_eq 1
  obtain ⟨b0, b1, b2⟩ := c.budgets hD hq hq' hlo
  have f0 := c.D_from_E 0; have f1 := c.D_from_E 1; have f2 := c.D_from_E 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at f0 f1 f2
  -- endpoints: `0 < s < m`
  have hs : 0 < s := by
    rcases eq_or_lt_of_le hs0 with h | h
    · exfalso; subst h; exact c.low_triple (c.zero_mem 2) (c.zero_mem 0) (by simpa using hy)
    · exact h
  have hsm' : s < c.D 1 / 3 := by
    rcases eq_or_lt_of_le hsm with h | h
    · exfalso
      exact c.high_triple (c.L_mem 0) hy (c.L_mem 2) (by rw [h]; omega)
    · exact h
  have pairing := c.strip_pairing h31 hs hsm' hy
  have nn : ∀ F : Finset ℤ, (0 : ℤ) ≤ F.card := fun F => by positivity
  have := nn (lostI (c.chS 2 (c.D 1)) (c.D 1 / 3)); have := nn (lostI (c.chS 1 (c.D 2)) (c.D 2 / 3))
  have := nn (lostI (c.chS 0 (c.D 2)) (c.D 2 / 3)); have := nn (lostI (c.chS 2 (c.D 0)) (c.D 0 / 3))
  have := nn (lostI (c.chS 1 (c.D 0)) (c.D 0 / 3)); have := nn (lostI (c.chS 0 (c.D 1)) (c.D 1 / 3))
  have he0 := he 0; have he1 := he 1; have he2 := he 2
  -- `m ≤ n`
  have hmn : c.D 1 / 3 ≤ c.D 2 / 3 := by omega
  have lowm := c.low_matching (lo := s - min s (c.D 0 / 3)) (hi := s) hy (by omega) (by omega) le_rfl (by omega)
  have highm := c.high_matching (lo := s + c.D 2 / 3 - c.D 1 / 3)
    (hi := min (s + c.D 2 / 3 + c.D 0 / 3 - c.D 1 / 3) (c.D 2 / 3)) h30 h31 h32 hy (by omega) (by omega)
    (min_le_left _ _) (min_le_right _ _)
  refine DenseNum.strip (m := c.D 1 / 3) (n := c.D 2 / 3) (l := c.D 0 / 3) (x := c.D 2 / 3 + c.D 1 / 3 + 2 - c.E 0)
    (y := c.D 2 / 3 + c.D 0 / 3 + 2 - c.E 1) (z := c.D 0 / 3 + c.D 1 / 3 + 2 - c.E 2)
    (ex := c.ee 0) (ey := c.ee 1) (ez := c.ee 2) (s := s)
    ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, ⟨he0, he1, he2⟩, by omega,
      by omega, by omega, by omega, hlarge, htXZ, htYZ⟩ hs hsm' (by omega) (by omega) (by omega) ?_
  intro hm2 hy2
  have := c.strip_tight h30 h31 h32 hy hs hm2 hmn (by omega) (by omega)
  omega


-- ===== ChargeExtra =====

/-!
# ENDPOINT (E6), I8 with `h = k = 3`: external outliers (TIPS l.85–99)

`charge_extra0`: TIPS (2) minus any further low slack pairs `w ∈ (D₂, q − D₁)` of `(Y, Z)` ("any slack beyond
the charges used here can also be subtracted", TIPS l.29); the inequalities (7), integer addition, (8).
-/

/-- **TIPS (2) with extra slack.** -/
theorem charge_extra0 (hD1 : 0 ≤ c.D 1) (hD2 : 0 ≤ c.D 2) (hq : c.D 1 + c.D 2 < c.q) (hq' : c.D 1 + c.D 2 < c.q')
    (F : Finset ℤ) (hF : ∀ w ∈ F, c.D 2 < w ∧ w < c.q - c.D 1 ∧ w ∉ c.S 1 ∧ c.q - w ∉ c.S 2) :
    c.E 0 ≤ ((c.chS 2 (c.D 1)).card : ℤ) + (c.chS 1 (c.D 2)).card - F.card := by
  classical
  have h1 := c.tips_one hD1 hD2
  have hq0 : 0 ≤ c.q := by omega
  have hq'0 : 0 ≤ c.q' := by omega
  set D1 := c.D 1
  set D2 := c.D 2
  -- strip holes of side 1 indexed by `t ∈ [0, D1]`, of side 2 by `t ∈ [0, D2]`
  set H1 := (Icc 0 D1).filter (fun t => c.q - t ∉ c.S 1)
  set H2 := (Icc 0 D2).filter (fun t => c.q - t ∉ c.S 2)
  have hH1 : (holes (c.S 1) (c.q - D1) c.q) = H1.card := by
    unfold holes
    have : (Icc (c.q - D1) c.q).filter (· ∉ c.S 1) = H1.image (fun t => c.q - t) := by
      ext w; simp only [H1, mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨c.q - w, ⟨⟨by omega, by omega⟩, by simpa using h3⟩, by ring⟩
      · rintro ⟨t, ⟨⟨h1, h2⟩, h3⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, h3⟩
    rw [this, card_image_of_injective _ (sub_right_injective)]
  have hH2 : (holes (c.S 2) (c.q - D2) c.q) = H2.card := by
    unfold holes
    have : (Icc (c.q - D2) c.q).filter (· ∉ c.S 2) = H2.image (fun t => c.q - t) := by
      ext w; simp only [H2, mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨c.q - w, ⟨⟨by omega, by omega⟩, by simpa using h3⟩, by ring⟩
      · rintro ⟨t, ⟨⟨h1, h2⟩, h3⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, h3⟩
    rw [this, card_image_of_injective _ (sub_right_injective)]
  rw [hH1, hH2] at h1
  -- splitting the strip holes
  set A1 := H1.filter (fun t => t ∉ c.S 2)
  set A2 := H1.filter (fun t => t ∈ c.S 2 ∧ D1 - t ∉ c.V 2)
  set A3 := H1.filter (fun t => t ∈ c.S 2 ∧ D1 - t ∈ c.V 2)
  set B1 := H2.filter (fun t => t ∉ c.S 1)
  set B2 := H2.filter (fun t => t ∈ c.S 1 ∧ D2 - t ∉ c.V 1)
  set B3 := H2.filter (fun t => t ∈ c.S 1 ∧ D2 - t ∈ c.V 1)
  have hsplit1 : H1.card ≤ A1.card + A2.card + A3.card := by
    have : H1 ⊆ A1 ∪ A2 ∪ A3 := by
      intro t ht; simp only [A1, A2, A3, mem_union, mem_filter]; tauto
    exact (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hsplit2 : H2.card ≤ B1.card + B2.card + B3.card := by
    have : H2 ⊆ B1 ∪ B2 ∪ B3 := by
      intro t ht; simp only [B1, B2, B3, mem_union, mem_filter]; tauto
    exact (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hA3 : A3.card ≤ (c.chS 2 D1).card := card_le_card fun t ht => by
    simp only [A3, H1, chS, mem_filter, mem_Icc] at ht ⊢; exact ⟨ht.1.1, ht.2⟩
  have hB3 : B3.card ≤ (c.chS 1 D2).card := card_le_card fun t ht => by
    simp only [B3, H2, chS, mem_filter, mem_Icc] at ht ⊢; exact ⟨ht.1.1, ht.2⟩
  -- low holes: `A1` at `q − t`, `B1` at `t`
  have hlow : A1.card + B1.card + F.card ≤ c.sigma0 := by
    have hsl := slack_holes (c.S 1) (c.S 2) hq0 (fun y hy => (c.sub 1 y hy).1) (fun z hz => (c.sub 2 z hz).1)
      (fun y hy z hz => c.avoid_low hy hz)
    have hdisj : Disjoint (A1.image (fun t => c.q - t)) B1 := by
      rw [disjoint_left]; intro w hw hwB
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hw
      simp only [A1, B1, H1, H2, mem_filter, mem_Icc] at ht hwB; omega
    have hdisjF : Disjoint (A1.image (fun t => c.q - t) ∪ B1) F := by
      rw [disjoint_left]; intro w hw hwF
      have := hF w hwF
      rcases mem_union.1 hw with hw | hw
      · obtain ⟨t, ht, rfl⟩ := mem_image.1 hw
        simp only [A1, H1, mem_filter, mem_Icc] at ht; omega
      · simp only [B1, H2, mem_filter, mem_Icc] at hw; omega
    have hsub : A1.image (fun t => c.q - t) ∪ B1 ∪ F ⊆ (Icc 0 c.q).filter (fun w => w ∉ c.S 1 ∧ c.q - w ∉ c.S 2) := by
      intro w hw
      rcases mem_union.1 hw with hw | hwF
      swap
      · have := hF w hwF
        simp only [mem_filter, mem_Icc]; exact ⟨⟨by omega, by omega⟩, this.2.2⟩
      rcases mem_union.1 hw with hw | hw
      · obtain ⟨t, ht, rfl⟩ := mem_image.1 hw
        simp only [A1, H1, mem_filter, mem_Icc] at ht ⊢
        exact ⟨⟨by omega, by omega⟩, ht.1.2, by simpa using ht.2⟩
      · simp only [B1, H2, mem_filter, mem_Icc] at hw ⊢
        exact ⟨⟨by omega, by omega⟩, hw.2, hw.1.2⟩
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisjF, card_union_of_disjoint hdisj,
      card_image_of_injective _ (sub_right_injective)] at this
    unfold sigma0; unfold sigma0 at hsl
    have : ((A1.card + B1.card + F.card : ℕ) : ℤ) ≤
        ((Icc 0 c.q).filter (fun w => w ∉ c.S 1 ∧ c.q - w ∉ c.S 2)).card := by
      exact_mod_cast this
    push_cast at this; linarith
  -- high holes: `A2` at `q' − D1 + t` (in `V_1`), `B2` at `D2 − t`
  have hhigh : A2.card + B2.card ≤ c.sigma1 := by
    have hsl := slack_holes (c.V 1) (c.V 2) hq'0 (fun v hv => (V_range hv).1) (fun v hv => (V_range hv).1)
      (fun y hy z hz => by
        have := c.hi_avoid (X := 0) (Y := 1) (Z := 2) (by decide) (by decide) (by decide)
          (q'_perm (by decide) (by decide) (by decide)) (zero_mem_V 0) hy hz
        simpa using this)
    have hm1 : c.L 1 - c.q' = c.q - D1 := c.margin_le 1
    have hm2 : c.L 2 - c.q' = c.q - D2 := c.margin_le 2
    have hdisj : Disjoint (A2.image (fun t => c.q' - D1 + t)) (B2.image (fun t => D2 - t)) := by
      rw [disjoint_left]; intro w hw hwB
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hw
      obtain ⟨t', ht', he⟩ := mem_image.1 hwB
      simp only [A2, B2, H1, H2, mem_filter, mem_Icc] at ht ht'; omega
    have hsub : A2.image (fun t => c.q' - D1 + t) ∪ B2.image (fun t => D2 - t) ⊆
        (Icc 0 c.q').filter (fun w => w ∉ c.V 1 ∧ c.q' - w ∉ c.V 2) := by
      intro w hw
      rcases mem_union.1 hw with hw | hw
      · obtain ⟨t, ht, rfl⟩ := mem_image.1 hw
        simp only [A2, H1, mem_filter, mem_Icc] at ht ⊢
        refine ⟨⟨by omega, by omega⟩, fun hv => ht.1.2 ?_, by
          rw [show c.q' - (c.q' - D1 + t) = D1 - t by ring]; exact ht.2.2⟩
        obtain ⟨x, hx, hxe⟩ := mem_V.1 hv
        rw [show c.q - t = x by omega]; exact hx
      · obtain ⟨t, ht, rfl⟩ := mem_image.1 hw
        simp only [B2, H2, mem_filter, mem_Icc] at ht ⊢
        refine ⟨⟨by omega, by omega⟩, ht.2.2, fun hv => ht.1.2 ?_⟩
        obtain ⟨x, hx, hxe⟩ := mem_V.1 hv
        rw [show c.q - t = x by omega]; exact hx
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ (add_right_injective _),
      card_image_of_injective _ (sub_right_injective)] at this
    rw [← sigHi12]; unfold sigHi
    have hc1 : ((c.V 1).filter (· ≤ c.q')).card = ((c.V 1).filter (· ≤ c.q')).card := rfl
    have : ((A2.card + B2.card : ℕ) : ℤ) ≤ ((Icc 0 c.q').filter (fun w => w ∉ c.V 1 ∧ c.q' - w ∉ c.V 2)).card := by
      exact_mod_cast this
    push_cast at this; linarith
  have : (H1.card : ℤ) + H2.card ≤ A1.card + A2.card + A3.card + (B1.card + B2.card + B3.card) := by
    exact_mod_cast Nat.add_le_add hsplit1 hsplit2
  have : (A3.card : ℤ) ≤ (c.chS 2 D1).card := by exact_mod_cast hA3
  have : (B3.card : ℤ) ≤ (c.chS 1 D2).card := by exact_mod_cast hB3
  linarith

theorem rot_rot_chS (Z : Fin 3) (D : ℤ) : c.rot.rot.chS Z D = c.chS (Z + 1 + 1) D := rfl

/-- `#{t ∈ (a, b] : P ∧ ¬Q} ≥ #{t ∈ (a, b] : P} − #{t ∈ [0, b] : Q}` for `0 ≤ a`. -/
theorem count_diff (P Q : ℤ → Prop) [DecidablePred P] [DecidablePred Q] {a b : ℤ} (ha : 0 ≤ a) :
    (((Icc (a + 1) b).filter P).card : ℤ) - ((Icc 0 b).filter Q).card ≤
      ((Icc (a + 1) b).filter (fun t => P t ∧ ¬ Q t)).card := by
  have h1 : (Icc (a + 1) b).filter P ⊆ (Icc (a + 1) b).filter (fun t => P t ∧ ¬ Q t) ∪ (Icc 0 b).filter Q := by
    intro t ht
    simp only [mem_filter, mem_Icc, mem_union] at ht ⊢
    by_cases hq : Q t
    · right; exact ⟨⟨by omega, ht.1.2⟩, hq⟩
    · left; exact ⟨ht.1, ht.2, hq⟩
  have := (card_le_card h1).trans (card_union_le _ _)
  have : (((Icc (a + 1) b).filter P).card : ℤ) ≤ ((Icc (a + 1) b).filter (fun t => P t ∧ ¬ Q t)).card +
      ((Icc 0 b).filter Q).card := by exact_mod_cast this
  linarith

/-- Lost indices of a list contain the indices of missing low points. -/
theorem lost_ge_missing (Z : Fin 3) (D a : ℤ) :
    (((Icc 0 a).filter (fun t => 3 * t ∉ c.S Z)).card : ℤ) ≤ (lostI (c.chS Z D) a).card := by
  have : (Icc 0 a).filter (fun t => 3 * t ∉ c.S Z) ⊆ lostI (c.chS Z D) a := fun t ht => by
    simp only [mem_filter] at ht
    exact mem_lostI.2 ⟨mem_Icc.1 ht.1, fun h => ht.2 (mem_chS.1 h).2.1⟩
  exact_mod_cast card_le_card this

/-- **(7) for `X`** (TIPS l.88–90): `B_X ≥ a_Z − f_Y`, `a_Z = #{t ≤ K : 3t ∉ S₂}`,
`f_Y = #{s ≤ K : q − 3s ∈ S₁}`. -/
theorem seven_X {N K : ℤ} (hD : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ N) (hq : 2 * N < c.q) (hq' : 2 * N < c.q')
    (hlo : ∀ j, ∀ x ∈ c.S j, x ≤ N → 3 ∣ x) (h31 : 3 ∣ c.D 1) (hK : c.D 1 / 3 ≤ K)
    (hKq : 3 * K + N < c.q) :
    ((Icc 0 K).filter (fun t => 3 * t ∉ c.S 2)).card - ((Icc 0 K).filter (fun s => c.q - 3 * s ∈ c.S 1)).card ≤
      c.D 2 / 3 + c.D 1 / 3 + 2 - c.E 0 := by
  set m := c.D 1 / 3
  have hD1 : c.D 1 = 3 * m := by omega
  have hm0 : 0 ≤ m := by have := (hD 1).1; omega
  set T := (Icc (m + 1) K).filter (fun t => 3 * t ∉ c.S 2 ∧ ¬ (c.q - 3 * t ∈ c.S 1))
  have hch := c.charge_extra0 (hD 1).1 (hD 2).1 (by have := hD 1; have := hD 2; omega)
    (by have := hD 1; have := hD 2; omega) (T.image (fun t => c.q - 3 * t)) (fun w hw => by
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hw
      simp only [T, mem_filter, mem_Icc] at ht
      have := hD 2
      exact ⟨by omega, by omega, ht.2.2, by rw [show c.q - (c.q - 3 * t) = 3 * t by ring]; exact ht.2.1⟩)
  rw [card_image_of_injective _ (fun a b (h : c.q - 3 * a = c.q - 3 * b) => by omega)] at hch
  have a := card_le_lost (by omega) (c.chS_three 2 (hD 1).2 hlo)
  have b := card_le_lost (by have := (hD 2).1; omega) (c.chS_three 1 (hD 2).2 hlo)
  have hb0 : (0 : ℤ) ≤ (lostI (c.chS 1 (c.D 2)) (c.D 2 / 3)).card := by positivity
  have l1 := c.lost_ge_missing 2 (c.D 1) m
  have sp := count_split (fun t => 3 * t ∉ c.S 2) 0 m K (by omega) hK
  have cd := count_diff (fun t => 3 * t ∉ c.S 2) (fun s => c.q - 3 * s ∈ c.S 1) hm0 (b := K)
  linarith

/-- **(7) for `Z`** (TIPS l.88–90): `B_Z ≥ a_X − f_Y`. -/
theorem seven_Z {N K : ℤ} (hD : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ N) (hq : 2 * N < c.q) (hq' : 2 * N < c.q')
    (hlo : ∀ j, ∀ x ∈ c.S j, x ≤ N → 3 ∣ x) (h31 : 3 ∣ c.D 1) (hK : c.D 1 / 3 ≤ K)
    (hKq : 3 * K + N < c.q) :
    ((Icc 0 K).filter (fun t => 3 * t ∉ c.S 0)).card - ((Icc 0 K).filter (fun s => c.q - 3 * s ∈ c.S 1)).card ≤
      c.D 0 / 3 + c.D 1 / 3 + 2 - c.E 2 := by
  set m := c.D 1 / 3
  have hD1 : c.D 1 = 3 * m := by omega
  have hm0 : 0 ≤ m := by have := (hD 1).1; omega
  set T := (Icc (m + 1) K).filter (fun t => 3 * t ∉ c.S 0 ∧ ¬ (c.q - 3 * t ∈ c.S 1))
  have e1 : c.rot.rot.D 1 = c.D 0 := by rw [rot_D, rot_D]; rfl
  have e2 : c.rot.rot.D 2 = c.D 1 := by rw [rot_D, rot_D]; rfl
  have hch := c.rot.rot.charge_extra0 (by rw [e1]; exact (hD 0).1) (by rw [e2]; exact (hD 1).1)
    (by rw [e1, e2]; have := hD 0; have := hD 1; exact (by omega : c.D 0 + c.D 1 < c.q))
    (by rw [e1, e2, rot_q', rot_q']; have := hD 0; have := hD 1; omega)
    (T.image (fun t => 3 * t)) (fun w hw => by
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hw
      simp only [T, mem_filter, mem_Icc] at ht
      rw [e1, e2]
      have := hD 0
      exact ⟨by omega, by change 3 * t < c.q - c.D 0; omega, ht.2.1, ht.2.2⟩)
  rw [card_image_of_injective _ (fun a b (h : 3 * a = 3 * b) => by omega), e1, e2] at hch
  simp only [rot_E, rot_chS] at hch
  change c.E 2 ≤ ((c.chS 1 (c.D 0)).card : ℤ) + (c.chS 0 (c.D 1)).card - T.card at hch
  have a := card_le_lost (by omega) (c.chS_three 0 (hD 1).2 hlo)
  have b := card_le_lost (by have := (hD 0).1; omega) (c.chS_three 1 (hD 0).2 hlo)
  have hb0 : (0 : ℤ) ≤ (lostI (c.chS 1 (c.D 0)) (c.D 0 / 3)).card := by positivity
  have l1 := c.lost_ge_missing 0 (c.D 1) m
  have sp := count_split (fun t => 3 * t ∉ c.S 0) 0 m K (by omega) hK
  have cd := count_diff (fun t => 3 * t ∉ c.S 0) (fun s => c.q - 3 * s ∈ c.S 1) hm0 (b := K)
  linarith

/-- **(7) for `Y`** (TIPS l.88–90): `B_Y ≥ a_X + a_Z − f_X − f_Z`. -/
theorem seven_Y {N K : ℤ} (hD : ∀ i, 0 ≤ c.D i ∧ c.D i ≤ N) (hq : 2 * N < c.q) (hq' : 2 * N < c.q')
    (hlo : ∀ j, ∀ x ∈ c.S j, x ≤ N → 3 ∣ x) (h30 : 3 ∣ c.D 0) (h32 : 3 ∣ c.D 2) (hK0 : c.D 0 / 3 ≤ K)
    (hK2 : c.D 2 / 3 ≤ K) (hKq : 6 * K + N < c.q) :
    ((Icc 0 K).filter (fun t => 3 * t ∉ c.S 0)).card + ((Icc 0 K).filter (fun t => 3 * t ∉ c.S 2)).card -
      ((Icc 0 K).filter (fun s => c.q - 3 * s ∈ c.S 0)).card -
        ((Icc 0 K).filter (fun s => c.q - 3 * s ∈ c.S 2)).card ≤
      c.D 2 / 3 + c.D 0 / 3 + 2 - c.E 1 := by
  set n := c.D 2 / 3
  set l := c.D 0 / 3
  have hD2 : c.D 2 = 3 * n := by omega
  have hD0 : c.D 0 = 3 * l := by omega
  have hn0 : 0 ≤ n := by have := (hD 2).1; omega
  have hl0 : 0 ≤ l := by have := (hD 0).1; omega
  set T1 := (Icc (l + 1) K).filter (fun t => 3 * t ∉ c.S 2 ∧ ¬ (c.q - 3 * t ∈ c.S 0))
  set T2 := (Icc (n + 1) K).filter (fun t => 3 * t ∉ c.S 0 ∧ ¬ (c.q - 3 * t ∈ c.S 2))
  have e1 : c.rot.D 1 = c.D 2 := by rw [rot_D]; rfl
  have e2 : c.rot.D 2 = c.D 0 := by rw [rot_D]; rfl
  have hdisj : Disjoint (T1.image (fun t => 3 * t)) (T2.image (fun t => c.q - 3 * t)) := by
    rw [disjoint_left]; intro w hw hw'
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hw
    obtain ⟨t', ht', he⟩ := mem_image.1 hw'
    simp only [T1, T2, mem_filter, mem_Icc] at ht ht'
    have := (hD 0).1; have := (hD 0).2; omega
  have hch := c.rot.charge_extra0 (by rw [e1]; exact (hD 2).1) (by rw [e2]; exact (hD 0).1)
    (by rw [e1, e2]; have := hD 0; have := hD 2; exact (by omega : c.D 2 + c.D 0 < c.q))
    (by rw [e1, e2, rot_q']; have := hD 0; have := hD 2; omega)
    (T1.image (fun t => 3 * t) ∪ T2.image (fun t => c.q - 3 * t)) (fun w hw => by
      rw [e1, e2]
      have := hD 0; have := hD 2
      rcases mem_union.1 hw with hw | hw
      · obtain ⟨t, ht, rfl⟩ := mem_image.1 hw
        simp only [T1, mem_filter, mem_Icc] at ht
        exact ⟨by omega, by change 3 * t < c.q - c.D 2; omega, ht.2.1, ht.2.2⟩
      · obtain ⟨t, ht, rfl⟩ := mem_image.1 hw
        simp only [T2, mem_filter, mem_Icc] at ht
        refine ⟨by omega, by change c.q - 3 * t < c.q - c.D 2; omega, ht.2.2, ?_⟩
        change c.q - (c.q - 3 * t) ∉ c.S 0
        rw [show c.q - (c.q - 3 * t) = 3 * t by ring]; exact ht.2.1)
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ (fun a b (h : 3 * a = 3 * b) => by omega),
    card_image_of_injective _ (fun a b (h : c.q - 3 * a = c.q - 3 * b) => by omega), e1, e2] at hch
  simp only [rot_E, rot_chS] at hch
  change c.E 1 ≤ ((c.chS 0 (c.D 2)).card : ℤ) + (c.chS 2 (c.D 0)).card - ((T1.card + T2.card : ℕ) : ℤ) at hch
  push_cast at hch
  have a := card_le_lost hn0 (c.chS_three 0 (hD 2).2 hlo)
  have b := card_le_lost hl0 (c.chS_three 2 (hD 0).2 hlo)
  have l1 := c.lost_ge_missing 0 (c.D 2) n
  have l2 := c.lost_ge_missing 2 (c.D 0) l
  have sp1 := count_split (fun t => 3 * t ∉ c.S 0) 0 n K (by omega) hK2
  have sp2 := count_split (fun t => 3 * t ∉ c.S 2) 0 l K (by omega) hK0
  have cd1 := count_diff (fun t => 3 * t ∉ c.S 2) (fun s => c.q - 3 * s ∈ c.S 0) hl0 (b := K)
  have cd2 := count_diff (fun t => 3 * t ∉ c.S 0) (fun s => c.q - 3 * s ∈ c.S 2) hn0 (b := K)
  linarith

end LiftCfg

end BridgePlan.HalfA
