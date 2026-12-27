import P.Bridge.HalfB.HighSum
import P.Bridge.HalfB.SeamCount

/-!
# Block `HalfB`: counts at a positive lift (paper w8b-s4.tex, Lemma w8b-pos (a), (b), (d))

Cut notation with `q ≥ 0` (paper w8-s3.tex Def. w8-cutnot, w8b-s4.tex before Lemma w8b-pos), for the
window `n` (the paper's `N`) and the cyclic permutation `(X, Y, Z) = (i, j3 i, k3 i)`:

* `s i = |X ∩ [0, q]|`, `sg i = σ_X = q + 1 − s_Y − s_Z`;
* `Pp n i = P⁺_X` (holes of `X` in `(q, n − m_X]`), `Ap n = A⁺ = Σ P⁺`;
* `beta n i = β_X = e_X + d_Y + d_Z`;
* `JJ i = J_X = [0, q] ∖ (q − S_X)`;
* `FF n i = F_X = H_Y + H_Z`, `th n i = θ_X = |F_X| − (h_Y + h_Z − 1)`.

`CutHyp K n` collects what the lemmas need from an exact cut: `q ≥ 0`, all `D_X ≤ n`, the window
`2n + 1 ≤ Qs`, `D_X ≥ 0` (input (I1)), and every high deficit through `n` at most `n / 2` (the paper's (w8b-exact)
`H_X ⊆ [0, N/4]` is stronger). It follows from `CleanCut k` for `k ≥ 16` (`CutBridge.lean`).

Proved here: Lemma w8b-cutid (c) (`P_split`), Lemma w8b-pos (a) (`D_ne_q`, `D_identity`), (b)
(`F_card_le`, with its pointwise parts), (d) (`short_bound`), and the "slack unit" pairing of
Section w8b-three used in (d) and later (`pair_count`). All finite, from avoidance only.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB.Config

variable {p : ℕ} (K : Config p)

/-- `|X ∩ [0, q]|`. -/
def s (i : Fin 3) : ℤ := ((K.S i).filter (fun v => v ≤ K.q)).card
/-- `σ_X = q + 1 − s_Y − s_Z`. -/
def sg (i : Fin 3) : ℤ := K.q + 1 - K.s (j3 i) - K.s (k3 i)
/-- `P⁺_X`: holes of `X` in `(q, n − m_X]`. -/
def Pp (n : ℤ) (i : Fin 3) : ℤ := ((Icc (K.q + 1) (n - K.m i)) \ K.S i).card
def Ap (n : ℤ) : ℤ := K.Pp n 0 + K.Pp n 1 + K.Pp n 2
def beta (n : ℤ) (i : Fin 3) : ℤ := K.e i + K.d n (j3 i) + K.d n (k3 i)
/-- `J_X = [0, q] ∖ (q − S_X)`. -/
def JJ (i : Fin 3) : Finset ℤ := (Icc 0 K.q).filter (fun v => K.q - v ∉ K.S i)
def FF (n : ℤ) (i : Fin 3) : Finset ℤ := K.H n (j3 i) + K.H n (k3 i)
def th (n : ℤ) (i : Fin 3) : ℤ := (K.FF n i).card - (K.h n (j3 i) + K.h n (k3 i) - 1)

/-- What the lemmas use from an exact cut. -/
structure CutHyp (n : ℤ) : Prop where
  n_nn : 0 ≤ n
  q_nn : 0 ≤ K.q
  D_nn : ∀ i, 0 ≤ K.D i
  D_le : ∀ i, K.D i ≤ n
  Qs_ge : 2 * n + 1 ≤ K.Qs
  H_half : ∀ i, ∀ v ∈ K.H n i, 2 * v ≤ n

variable {K}

theorem CutHyp.window {n : ℤ} (hc : K.CutHyp n) : K.Window n :=
  ⟨fun i => by have := hc.D_le i; have := hc.q_nn; simp only [m]; omega, hc.Qs_ge⟩

theorem zero_mem_H {n : ℤ} (hn : 0 ≤ n) (i : Fin 3) : (0 : ℤ) ∈ K.H n i := by
  rw [K.mem_H, K.mem_dfc]
  have := K.sub i (K.L_mem i)
  simp only [mem_Icc] at this
  refine ⟨⟨by simpa using K.L_mem i, le_rfl, this.1⟩, hn⟩

theorem H_nonneg {n : ℤ} {i : Fin 3} {v : ℤ} (hv : v ∈ K.H n i) : 0 ≤ v :=
  (K.mem_dfc.1 (K.mem_H.1 hv).1).2.1

theorem FF_nonneg {n : ℤ} {i : Fin 3} {s : ℤ} (hs : s ∈ K.FF n i) : 0 ≤ s := by
  obtain ⟨v, hv, w, hw, rfl⟩ := mem_add.1 hs
  have := H_nonneg hv; have := H_nonneg hw; omega

theorem FF_le {n : ℤ} (hc : K.CutHyp n) {i : Fin 3} {s : ℤ} (hs : s ∈ K.FF n i) : s ≤ n := by
  obtain ⟨v, hv, w, hw, rfl⟩ := mem_add.1 hs
  have := hc.H_half _ v hv; have := hc.H_half _ w hw; omega

/-- Lemma w8-cutid (c): `P_X = q + 1 − s_X + P⁺_X`. -/
theorem P_split {n : ℤ} (hc : K.CutHyp n) (i : Fin 3) :
    K.P n i = K.q + 1 - K.s i + K.Pp n i := by
  have hq := hc.q_nn
  have hD := hc.D_le i
  have hsplit : (Icc 0 (n - K.m i)) \ K.S i =
      ((Icc 0 K.q) \ K.S i) ∪ ((Icc (K.q + 1) (n - K.m i)) \ K.S i) := by
    ext v; by_cases hv : v ∈ K.S i <;> simp only [mem_sdiff, mem_union, mem_Icc, hv, m,
      not_true_eq_false, not_false_eq_true, and_true, and_false, or_false] <;> omega
  have hdisj : Disjoint ((Icc 0 K.q) \ K.S i) ((Icc (K.q + 1) (n - K.m i)) \ K.S i) := by
    rw [Finset.disjoint_left]; intro v h1 h2; simp only [mem_sdiff, mem_Icc] at h1 h2; omega
  have hlow : (((Icc 0 K.q) \ K.S i).card : ℤ) = K.q + 1 - K.s i := by
    have h1 := Finset.card_sdiff_add_card_inter (Icc 0 K.q) (K.S i)
    have h2 : Icc 0 K.q ∩ K.S i = (K.S i).filter (fun v => v ≤ K.q) := by
      ext v
      simp only [mem_inter, mem_Icc, mem_filter]
      constructor
      · rintro ⟨⟨-, h⟩, hv⟩; exact ⟨hv, h⟩
      · rintro ⟨hv, h⟩
        have := K.sub i hv; simp only [mem_Icc] at this
        exact ⟨⟨this.1, h⟩, hv⟩
    rw [h2, Int.card_Icc] at h1
    unfold s
    have : ((K.q + 1 - 0).toNat : ℤ) = K.q + 1 := by rw [Int.toNat_of_nonneg (by omega)]; ring
    omega
  unfold P Pp
  rw [hsplit, card_union_of_disjoint hdisj]
  push_cast
  omega

/-- The forbidden sum in cyclic order, for integers. -/
theorem avoid3 (i : Fin 3) {a b c : ℤ} (ha : a ∈ K.S i) (hb : b ∈ K.S (j3 i)) (hc : c ∈ K.S (k3 i))
    (h : a + b + c = K.q) : False :=
  K.avoid_cyc i ha hb hc ⟨0, by omega⟩

theorem j3_k3 (i : Fin 3) : j3 (j3 i) = k3 i := by fin_cases i <;> rfl
theorem k3_j3 (i : Fin 3) : k3 (j3 i) = i := by fin_cases i <;> rfl
theorem j3_k3' (i : Fin 3) : j3 (k3 i) = i := by fin_cases i <;> rfl
theorem k3_k3 (i : Fin 3) : k3 (k3 i) = j3 i := by fin_cases i <;> rfl

/-- The forbidden sum with the last two sides swapped. -/
theorem avoid3' (i : Fin 3) {a b c : ℤ} (ha : a ∈ K.S i) (hb : b ∈ K.S (k3 i)) (hc : c ∈ K.S (j3 i))
    (h : a + b + c = K.q) : False := by
  apply K.avoid3 (k3 i) hb (by rw [j3_k3']; exact ha) (by rw [k3_k3]; exact hc)
  linarith

theorem zero_mem_JJ (hq : 0 ≤ K.q) (i : Fin 3) : (0 : ℤ) ∈ K.JJ i := by
  simp only [JJ, mem_filter, mem_Icc, sub_zero]
  refine ⟨⟨le_rfl, hq⟩, fun h => K.avoid3 i h (K.zero_mem _) (K.zero_mem _) (by ring)⟩

theorem q_notMem_JJ (i : Fin 3) : K.q ∉ K.JJ i := by
  simp only [JJ, mem_filter, sub_self, not_and, not_not]
  intro _; exact K.zero_mem i

/-- `S_Y ∩ [0, q] ⊆ J_X` (both other sides). -/
theorem S_sub_JJ_j (i : Fin 3) {v : ℤ} (hv : v ∈ K.S (j3 i)) (hq : v ≤ K.q) : v ∈ K.JJ i := by
  have := K.sub _ hv; simp only [mem_Icc] at this
  simp only [JJ, mem_filter, mem_Icc]
  exact ⟨⟨this.1, hq⟩, fun h => K.avoid3 i h hv (K.zero_mem _) (by ring)⟩

theorem S_sub_JJ_k (i : Fin 3) {v : ℤ} (hv : v ∈ K.S (k3 i)) (hq : v ≤ K.q) : v ∈ K.JJ i := by
  have := K.sub _ hv; simp only [mem_Icc] at this
  simp only [JJ, mem_filter, mem_Icc]
  exact ⟨⟨this.1, hq⟩, fun h => K.avoid3 i h (K.zero_mem _) hv (by ring)⟩

/-- `(S_Y + S_Z) ∩ [0, q] ⊆ J_X`. -/
theorem sum_mem_JJ (i : Fin 3) {a b : ℤ} (ha : a ∈ K.S (j3 i)) (hb : b ∈ K.S (k3 i))
    (hq : a + b ≤ K.q) : a + b ∈ K.JJ i := by
  have := K.sub _ ha; have := K.sub _ hb; simp only [mem_Icc] at *
  simp only [JJ, mem_filter, mem_Icc]
  exact ⟨⟨by omega, hq⟩, fun h => K.avoid3 i h ha hb (by ring)⟩

theorem card_JJ (hq : 0 ≤ K.q) (i : Fin 3) : ((K.JJ i).card : ℤ) = K.q + 1 - K.s i := by
  have h1 := Finset.card_filter_add_card_filter_not (s := Icc 0 K.q) (fun v => K.q - v ∉ K.S i)
  have h2 : ((Icc 0 K.q).filter (fun v => ¬ (K.q - v ∉ K.S i))).card =
      ((K.S i).filter (fun v => v ≤ K.q)).card := by
    apply Finset.card_bij (fun v _ => K.q - v)
    · intro v hv; simp only [mem_filter, mem_Icc, not_not] at hv ⊢; exact ⟨hv.2, by omega⟩
    · intro a _ b _ e; simpa using e
    · intro v hv
      simp only [mem_filter] at hv
      have := K.sub i hv.1; simp only [mem_Icc] at this
      exact ⟨K.q - v, by simp only [mem_filter, mem_Icc, not_not]; exact
        ⟨⟨by omega, by omega⟩, by simpa using hv.1⟩, by ring⟩
  rw [Int.card_Icc, h2] at h1
  unfold JJ s
  have : ((K.q + 1 - 0).toNat : ℤ) = K.q + 1 := by rw [Int.toNat_of_nonneg (by omega)]; ring
  omega

theorem card_JJ_sdiff (hq : 0 ≤ K.q) (i l : Fin 3)
    (hsub : ∀ v ∈ K.S l, v ≤ K.q → v ∈ K.JJ i) :
    ((K.JJ i \ K.S l).card : ℤ) = K.q + 1 - K.s i - K.s l := by
  have hsub' : (K.S l).filter (fun v => v ≤ K.q) ⊆ K.JJ i := by
    intro v hv; simp only [mem_filter] at hv; exact hsub v hv.1 hv.2
  have e1 : K.JJ i \ K.S l = K.JJ i \ (K.S l).filter (fun v => v ≤ K.q) := by
    ext v; simp only [mem_sdiff, mem_filter, JJ, mem_Icc]; tauto
  rw [e1, card_sdiff_of_subset hsub', Nat.cast_sub (card_le_card hsub'), card_JJ hq i]
  simp only [s]

theorem card_JJ_sub_j (hq : 0 ≤ K.q) (i : Fin 3) :
    ((K.JJ i \ K.S (j3 i)).card : ℤ) = K.sg (k3 i) := by
  rw [card_JJ_sdiff hq i _ (fun v hv h => K.S_sub_JJ_j i hv h)]
  simp only [sg, j3_k3', k3_k3]; try ring

theorem card_JJ_sub_k (hq : 0 ≤ K.q) (i : Fin 3) :
    ((K.JJ i \ K.S (k3 i)).card : ℤ) = K.sg (j3 i) := by
  rw [card_JJ_sdiff hq i _ (fun v hv h => K.S_sub_JJ_k i hv h)]
  simp only [sg, j3_k3, k3_j3]; try ring

/-- **Slack units** (Section w8b-three; used in Lemma w8b-pos (d)): if `w ∉ J_X`, the pairs `(i, w − i)`,
`1 ≤ i ≤ w − 1`, with both entries in `J_X` number at most `σ_Y + σ_Z`. -/
theorem pair_count (hq : 0 ≤ K.q) (i : Fin 3) (w : ℤ) (hw : w ∉ K.JJ i) (hwq : w ≤ K.q) :
    (((Icc 1 (w - 1)).filter (fun a => a ∈ K.JJ i ∧ w - a ∈ K.JJ i)).card : ℤ) ≤
      K.sg (j3 i) + K.sg (k3 i) := by
  set G := (Icc 1 (w - 1)).filter (fun a => a ∈ K.JJ i ∧ w - a ∈ K.JJ i)
  have hcov : G ⊆ (G.filter (fun a => a ∉ K.S (j3 i))) ∪ (G.filter (fun a => w - a ∉ K.S (k3 i))) := by
    intro a ha
    by_cases h1 : a ∈ K.S (j3 i)
    · by_cases h2 : w - a ∈ K.S (k3 i)
      · exfalso
        obtain ⟨ha1, -, -⟩ := Finset.mem_filter.1 ha
        rw [Finset.mem_Icc] at ha1
        apply hw
        have := K.sum_mem_JJ i h1 h2 (by omega)
        simpa using this
      · exact mem_union_right _ (mem_filter.2 ⟨ha, h2⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨ha, h1⟩)
  have c1 : (G.filter (fun a => a ∉ K.S (j3 i))).card ≤ (K.JJ i \ K.S (j3 i)).card := by
    apply card_le_card; intro a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
    obtain ⟨-, hJ, -⟩ := Finset.mem_filter.1 ha1
    exact Finset.mem_sdiff.2 ⟨hJ, ha2⟩
  have c2 : (G.filter (fun a => w - a ∉ K.S (k3 i))).card ≤ (K.JJ i \ K.S (k3 i)).card := by
    apply card_le_card_of_injOn (fun a => w - a)
    · intro a ha
      obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ha)
      obtain ⟨-, -, hJ⟩ := Finset.mem_filter.1 ha1
      exact Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨hJ, ha2⟩)
    · intro a _ b _ e; simpa using e
  have := (card_le_card hcov).trans (card_union_le _ _)
  have e1 := K.card_JJ_sub_j hq i
  have e2 := K.card_JJ_sub_k hq i
  push_cast at *
  omega

/-- **Lemma w8b-pos (a), first part**: `D_X ≠ q`. -/
theorem D_ne_q {n : ℤ} (hn : 0 ≤ n) (i : Fin 3) : K.D i ≠ K.q := by
  intro h
  apply K.highsum_hole i (zero_mem_H hn _) (zero_mem_H hn _) (K.zero_mem i)
  simp only [m, h]; ring

/-- **Lemma w8b-pos (a)**: `D_X = U + h_X − 3 − β_X − σ_Y − σ_Z − P⁺_X − A⁺`. -/
theorem D_identity {n : ℤ} (hc : K.CutHyp n) (i : Fin 3) :
    K.D i = K.U n + K.h n i - 3 - K.beta n i - K.sg (j3 i) - K.sg (k3 i) - K.Pp n i - K.Ap n := by
  have hm := K.m_identity hc.window i
  have p0 := P_split hc 0
  have p1 := P_split hc 1
  have p2 := P_split hc 2
  have hD : K.D i = K.m i + K.q := by simp [m]
  fin_cases i <;>
    simp only [beta, sg, Ap, Ptot, j3, k3, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceAdd] at * <;> linarith

/-- **Lemma w8b-pos (b), pointwise**: `s ∈ F_X`, `s ≥ m_X` gives `s − m_X ∉ X`. -/
theorem FF_hole {n : ℤ} {i : Fin 3} {s' : ℤ} (hs : s' ∈ K.FF n i) : s' - K.m i ∉ K.S i := by
  obtain ⟨v, hv, w, hw, rfl⟩ := mem_add.1 hs
  intro h
  exact K.highsum_hole i hv hw h rfl

theorem FF_mid {n : ℤ} {i : Fin 3} {s' : ℤ} (hs : s' ∈ K.FF n i) (h1 : K.m i ≤ s')
    (h2 : s' ≤ K.D i) : K.D i - s' ∈ K.JJ i := by
  have hq : K.D i = K.m i + K.q := by simp [m]
  simp only [JJ, mem_filter, mem_Icc]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  have := FF_hole hs
  rwa [show K.q - (K.D i - s') = s' - K.m i by omega]

theorem FF_high {n : ℤ} (hc : K.CutHyp n) {i : Fin 3} {s' : ℤ} (hs : s' ∈ K.FF n i)
    (h1 : K.D i < s') : s' - K.m i ∈ (Icc (K.q + 1) (n - K.m i)) \ K.S i := by
  have hq : K.D i = K.m i + K.q := by simp [m]
  have := FF_le hc hs
  simp only [mem_sdiff, mem_Icc]
  exact ⟨⟨by omega, by omega⟩, FF_hole hs⟩

/-- The part of `F_X` in `[m_X, D_X]` injects into `J_X ∩ [0, D_X − m_X... ]` by `s ↦ D_X − s`; the
part above `D_X` injects into the holes counted by `P⁺_X`. -/
theorem FF_high_card {n : ℤ} (hc : K.CutHyp n) (i : Fin 3) :
    (((K.FF n i).filter (fun s' => K.D i < s')).card : ℤ) ≤ K.Pp n i := by
  unfold Pp
  exact_mod_cast card_le_card_of_injOn (fun s' => s' - K.m i)
    (fun s' hs' => by
      simp only [coe_filter, Set.mem_ofPred_eq] at hs'
      exact FF_high hc hs'.1 hs'.2)
    (fun a _ b _ e => by simpa using e)

/-- **Lemma w8b-pos (b)**: `|F_X| ≤ (m_X)₊ + |J_X| + P⁺_X`. -/
theorem F_card_le {n : ℤ} (hc : K.CutHyp n) (i : Fin 3) :
    ((K.FF n i).card : ℤ) ≤ max (K.m i) 0 + (K.JJ i).card + K.Pp n i := by
  set F := K.FF n i
  have s1 := Finset.card_filter_add_card_filter_not (s := F) (fun s' => s' < K.m i)
  have s2 := Finset.card_filter_add_card_filter_not (s := F.filter (fun s' => ¬ s' < K.m i))
    (fun s' => s' ≤ K.D i)
  have c1 : ((F.filter (fun s' => s' < K.m i)).card : ℤ) ≤ max (K.m i) 0 := by
    have : (F.filter (fun s' => s' < K.m i)) ⊆ Icc 0 (K.m i - 1) := by
      intro a ha; simp only [mem_filter, mem_Icc] at ha ⊢; exact ⟨FF_nonneg ha.1, by omega⟩
    have := card_le_card this
    rw [Int.card_Icc] at this
    have h' : ((K.m i - 1 + 1 - 0).toNat : ℤ) ≤ max (K.m i) 0 := by
      rcases le_or_gt 0 (K.m i) with h | h
      · rw [Int.toNat_of_nonneg (by omega)]; omega
      · rw [Int.toNat_of_nonpos (by omega)]; simp
    omega
  have c2 : ((F.filter (fun s' => ¬ s' < K.m i)).filter (fun s' => s' ≤ K.D i)).card ≤
      (K.JJ i).card := by
    apply card_le_card_of_injOn (fun s' => K.D i - s')
    · intro a ha
      have ha := Finset.mem_coe.1 ha
      rw [Finset.mem_filter, Finset.mem_filter, not_lt] at ha
      exact FF_mid ha.1.1 ha.1.2 ha.2
    · intro a _ b _ e; simpa using e
  have c3 : ((F.filter (fun s' => ¬ s' < K.m i)).filter (fun s' => ¬ s' ≤ K.D i)).card ≤
      ((F.filter (fun s' => K.D i < s'))).card := by
    apply card_le_card; intro a ha; simp only [mem_filter, not_le] at ha ⊢; exact ⟨ha.1.1, ha.2⟩
  have c4 : ((F.filter (fun s' => K.D i < s')).card : ℤ) ≤ K.Pp n i := FF_high_card hc i
  push_cast at *
  omega

/-- **Lemma w8b-pos (d)**: for a short `X` (`D_X < q`),
`3 h_X − U ≥ β_X − 1 + A⁺ − P⁺_X + 2 θ_X`. -/
theorem short_bound {n : ℤ} (hc : K.CutHyp n) (i : Fin 3) (hshort : K.D i < K.q) :
    K.beta n i - 1 + K.Ap n - K.Pp n i + 2 * K.th n i ≤ 3 * K.h n i - K.U n := by
  classical
  have hq := hc.q_nn
  have hn := hc.n_nn
  have hDnn := hc.D_nn i
  set D := K.D i
  set J := K.JJ i
  set F := K.FF n i
  have hmD : K.m i = D - K.q := by simp [D, m]
  -- `|J ∩ [0, D]| ≥ |F| − P⁺`
  have hJD : ((F).card : ℤ) - K.Pp n i ≤ ((J.filter (fun v => v ≤ D)).card : ℤ) := by
    have s1 := Finset.card_filter_add_card_filter_not (s := F) (fun s' => s' ≤ D)
    have c1 : (F.filter (fun s' => s' ≤ D)).card ≤ (J.filter (fun v => v ≤ D)).card := by
      apply card_le_card_of_injOn (fun s' => D - s')
      · intro a ha
        simp only [coe_filter, Set.mem_ofPred_eq] at ha ⊢
        refine ⟨FF_mid ha.1 (by have := FF_nonneg ha.1; omega) ha.2, ?_⟩
        have := FF_nonneg ha.1; omega
      · intro a _ b _ e; simpa using e
    have c2 : (F.filter (fun s' => ¬ s' ≤ D)).card ≤ (F.filter (fun s' => D < s')).card := by
      apply card_le_card; intro a ha; simp only [mem_filter, not_le] at ha ⊢; exact ha
    have c3 : ((F.filter (fun s' => D < s')).card : ℤ) ≤ K.Pp n i := FF_high_card hc i
    push_cast at *
    omega
  -- the least `w ∈ (D, q]` not in `J`
  have hne : ((Icc (D + 1) K.q).filter (fun v => v ∉ J)).Nonempty :=
    ⟨K.q, by simp only [mem_filter, mem_Icc]; exact ⟨⟨by omega, le_rfl⟩, K.q_notMem_JJ i⟩⟩
  set w := ((Icc (D + 1) K.q).filter (fun v => v ∉ J)).min' hne with hw_def
  have hwm := min'_mem _ hne
  rw [← hw_def] at hwm
  simp only [mem_filter, mem_Icc] at hwm
  have hgap : ∀ v, D < v → v < w → v ∈ J := by
    intro v h1 h2
    by_contra hv
    have : w ≤ v := by
      rw [hw_def]; apply min'_le; simp only [mem_filter, mem_Icc]; exact ⟨⟨by omega, by omega⟩, hv⟩
    omega
  -- good pairs
  have hpairs := K.pair_count hq i w hwm.2 hwm.1.2
  -- the bad positions of `[1, w − 1]` lie in `[1, D] ∖ J`, each spoiling at most two pairs
  set B := (Icc 1 D).filter (fun v => v ∉ J)
  have hB : (B.card : ℤ) ≤ D + 1 - ((F).card - K.Pp n i) := by
    have s1 := Finset.card_filter_add_card_filter_not (s := Icc 1 D) (fun v => v ∉ J)
    have h0J : (0 : ℤ) ∈ J := K.zero_mem_JJ hq i
    have e : (J.filter (fun v => v ≤ D)) ⊆ insert 0 ((Icc 1 D).filter (fun v => ¬ v ∉ J)) := by
      intro v hv
      simp only [J, JJ, mem_filter, mem_Icc] at hv
      simp only [mem_insert, mem_filter, mem_Icc, not_not]
      rcases eq_or_lt_of_le hv.1.1.1 with h | h
      · left; omega
      · right; refine ⟨⟨by omega, hv.2⟩, ?_⟩
        simp only [J, JJ, mem_filter, mem_Icc]; exact hv.1
    have c1 : ((J.filter (fun v => v ≤ D)).card : ℤ) ≤
        ((Icc 1 D).filter (fun v => ¬ v ∉ J)).card + 1 := by
      exact_mod_cast (card_le_card e).trans (card_insert_le _ _)
    have hI : ((Icc (1 : ℤ) D).card : ℤ) = D := by
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
    have s1' : (B.card : ℤ) + ((Icc 1 D).filter (fun v => ¬ v ∉ J)).card = D := by
      have := congrArg (fun x : ℕ => (x : ℤ)) s1
      simp only [Nat.cast_add] at this
      rw [hI] at this; exact this
    linarith
  have hbad : ((w - 1 : ℤ)) - ((((Icc 1 (w - 1)).filter (fun a => a ∈ J ∧ w - a ∈ J)).card : ℤ))
      ≤ 2 * B.card := by
    have s1 := Finset.card_filter_add_card_filter_not (s := Icc 1 (w - 1))
      (fun a => a ∈ J ∧ w - a ∈ J)
    have hcov : (Icc 1 (w - 1)).filter (fun a => ¬ (a ∈ J ∧ w - a ∈ J)) ⊆
        B ∪ ((Icc 1 (w - 1)).filter (fun a => w - a ∈ B)) := by
      intro a ha
      simp only [mem_filter, mem_Icc, not_and_or] at ha
      simp only [mem_union, B, mem_filter, mem_Icc]
      rcases ha.2 with h | h
      · left
        refine ⟨⟨ha.1.1, ?_⟩, h⟩
        by_contra hD; push Not at hD; exact h (hgap a hD (by omega))
      · right
        refine ⟨ha.1, ⟨by omega, ?_⟩, h⟩
        by_contra hD; push Not at hD; exact h (hgap _ hD (by omega))
    have c2 : ((Icc 1 (w - 1)).filter (fun a => w - a ∈ B)).card ≤ B.card := by
      apply card_le_card_of_injOn (fun a => w - a)
      · intro a ha; simp only [coe_filter, Set.mem_ofPred_eq] at ha; exact ha.2
      · intro a _ b _ e; simpa using e
    have := (card_le_card hcov).trans (card_union_le _ _)
    rw [Int.card_Icc] at s1
    have : ((w - 1 + 1 - 1).toNat : ℤ) = w - 1 := by rw [Int.toNat_of_nonneg (by omega)]; ring
    push_cast at *
    omega
  have hDid := D_identity hc i
  have hth : K.th n i = (F.card : ℤ) - (K.h n (j3 i) + K.h n (k3 i) - 1) := rfl
  have hU : K.U n = K.h n i + K.h n (j3 i) + K.h n (k3 i) := by
    fin_cases i <;> simp [U, j3, k3] <;> ring
  -- assemble
  have hw1 : D + 1 ≤ w := hwm.1.1
  simp only [D] at *
  linarith

end BridgePlan.HalfB.Config
