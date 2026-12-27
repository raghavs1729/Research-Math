import P.Bridge.HalfB.Contact3
import P.Bridge.HalfB.Primary

/-!
# Block `HalfB`: the Stage 5 setting at a fixed prime, and the primary bound for a configuration

w8b-s5.tex, Section w8-S5. `S5 K N` collects, for a configuration `K` with exact cut `N`, everything
Stage 5 uses from extremality, as facts about `K` only:
* the cut (`CutHyp`), `q ≥ 2`, every set long (Prop. w8b-noshort), `e_X ≥ 0`, `e` even;
* no common-step progression tips (Lemma w8b-tips);
* Lemma w8b-five (f) (`f`) and the converse half of (e) (`forced`, saturation);
* the seam paths under the contact bound (`path`, Lemma w8b-seampath with Lemma w8b-contact);
* Lemma w8b-contact3 (`c3`);
* identification is impossible (`ident`, (I9)).
`s5_of` builds `S5` from an extremal lift on a clean cut (`k = 16`, `r ≥ 10`, `q ≥ 2`, no common
tips). Everything after this file is finite combinatorics on `K`.

Also: permutation forms of the `J_X` facts, `uu_le_P` (Lemma w8b-five (e), `u_Y(v) ≤ P_X`, with the
refinement `P_X − 1` when `α_X ≤ q`), `uu_pair` (`u_Y(α_X) + u_Z(α_X) ≤ α_X`), `five_c'`
(`2h_Y ≥ 1 + P_V + θ_Y`), and **`primary_cfg`** (Lemma w8b-primary for a configuration).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity Local Config

set_option linter.unusedSectionVars false

variable {p : ℕ}

/-- The Stage 5 setting. -/
structure S5 (K : Config p) (N : ℤ) : Prop where
  hc : K.CutHyp N
  q2 : 2 ≤ K.q
  long : ∀ l, K.q < K.D l
  e0 : ∀ l, 0 ≤ K.e l
  epar : (K.e 0 + K.e 1 + K.e 2) % 2 = 0
  np : ∀ g ≥ 1, ¬ CommonProg K N g
  f : ∀ X Y : Fin 3, X ≠ Y → K.q + 1 < K.aa N X → K.q + 1 < K.aa N Y → False
  forced : ∀ (i : Fin 3) (w : ℤ), K.q < w → w ≤ N - K.m i → w ∉ K.S i → w + K.m i ∈ K.FF N i
  path : ∀ (i : Fin 3) (v : ℤ), 0 ≤ v → v ≤ K.t N i - K.aa N (j3 i) → v ≤ K.t N i - K.aa N (k3 i) →
    K.cc N i ≤ v + 2 * cnt (K.H N i) v
  c3 : ∀ i : Fin 3, (∀ l, K.x l ≤ K.x i) → ∃ y ∈ K.V N (j3 i), ∃ z ∈ K.V N (k3 i),
    K.t N i + 3 - max (K.aa N (j3 i)) (K.aa N (k3 i)) ≤ K.Qs - y - z
  ident : ∀ i j : Fin 3, i ≠ j → K.S i = K.S j →
    (K.e i = 0 ∨ (K.e i = 1 ∧ ∀ l, l ≠ i → l ≠ j → K.e l = 0)) → False

variable [Fact p.Prime]

/-- **The Stage 5 setting** from an extremal lift on a clean cut. -/
theorem s5_of [PlanHyps] {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 10 ≤ trioR A B C)
    (c : HalfAI.LiftCfg p) (hl : c.IsLiftOf (side A B C)) {N : ℤ}
    (hcut : CleanCut 16 c.toConfig N) (hq2 : 2 ≤ c.q)
    (hnp : ∀ g ≥ 1, ¬ CommonProg c.toConfig N g) : S5 c.toConfig N := by
  set K := c.toConfig with hK
  have hf := cutFacts (le_refl 16) hcut
  have hqN := clean_q (le_refl 16) hcut
  have hqa : |c.q| = c.q := abs_of_nonneg (by omega)
  have hqN' : 16 * c.q ≤ N := by have : K.q = c.q := rfl; rw [this, hqa] at hqN; exact hqN
  have hc : K.CutHyp N := cutHyp_of_facts c hf (D_nonneg h c hl) (by omega) hqN'
  have hr1 : 1 ≤ trioR A B C := by omega
  have hp2 : p ≠ 2 := by have := hf.Np; have := hf.N_pos; omega
  refine ⟨hc, hq2, noshort h hr c hl (le_refl 16) hcut (by omega) hnp, e_nonneg h c hl,
    esum_even K hp2, hnp, fun X Y hXY hX hY => five_f h hr1 c hl hf (by omega) hqN' hXY hX hY,
    fun i w h1 h2 hw => hole_forced h c hl hf hc hqN' i h1 h2 hw,
    fun i v h0 h1 h2 => path_gen h hr1 c hl hf hqN i v h0 h1 h2,
    fun i hi => contact3 h hr c hl hf hqN i (Nat.cast_le.1 (hi (j3 i)))
      (Nat.cast_le.1 (hi (k3 i))), ?_⟩
  intro i j hij heq hs
  apply ident_false h (by omega) c hl hij heq
  have hrr : trioR A B C = K.r := trioR_lift c hl
  have hx : ∀ l, K.e l = ((c.S l).card : ℤ) - K.r - 3 := fun l => rfl
  rcases hs with hs | ⟨hs, hl3⟩
  · left; rw [hx] at hs; rw [hrr]; omega
  · right
    refine ⟨by rw [hx] at hs; rw [hrr]; omega, fun l h1 h2 => ?_⟩
    have := hl3 l h1 h2
    rw [hx] at this; rw [hrr]; omega


namespace Config

variable {K : Config p}

/-- The third index. -/
theorem third (a b : Fin 3) (hab : a ≠ b) : ∃ c, a ≠ c ∧ b ≠ c := by
  fin_cases a <;> fin_cases b <;> simp at hab <;> first
    | exact ⟨2, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨0, by decide, by decide⟩

theorem S_sub_JJ' {a b : Fin 3} (hab : a ≠ b) {v : ℤ} (hv : v ∈ K.S b) (hq : v ≤ K.q) :
    v ∈ K.JJ a := by
  rcases (show b = j3 a ∨ b = k3 a by fin_cases a <;> fin_cases b <;> simp_all [j3, k3] <;> decide)
    with rfl | rfl
  · exact K.S_sub_JJ_j a hv hq
  · exact K.S_sub_JJ_k a hv hq

theorem sum_mem_JJ' {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) {x y : ℤ}
    (hx : x ∈ K.S b) (hy : y ∈ K.S c) (hq : x + y ≤ K.q) : x + y ∈ K.JJ a := by
  rcases others hab hbc hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact K.sum_mem_JJ a hx hy hq
  · rw [add_comm]; exact K.sum_mem_JJ a hy hx (by omega)

theorem card_JJ_sub' (hq : 0 ≤ K.q) {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ((K.JJ a \ K.S b).card : ℤ) = K.sg c := by
  rcases others hab hbc hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact K.card_JJ_sub_j hq a
  · exact K.card_JJ_sub_k hq a

theorem sg_eq {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    K.sg a = K.q + 1 - K.s b - K.s c := by
  rcases others hab hbc hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · show K.q + 1 - K.s (j3 a) - K.s (k3 a) = _; ring

theorem FF_eq' (n : ℤ) {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    K.FF n a = K.H n b + K.H n c := K.FF_eq n hab hbc hac

/-- `ups` for a permutation. -/
theorem ups_le_P' {n : ℤ} (hc : K.CutHyp n) {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (hm : 0 ≤ K.m a) : ups (K.H n b) (K.H n c) (K.m a) ≤ K.P n a := by
  have := K.ups_le_P a hm (fun s hs => FF_le hc hs)
  rcases others hab hbc hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact this
  · rw [ups_comm]; exact this

theorem q_le_window {n : ℤ} (hc : K.CutHyp n) (i : Fin 3) : K.q ≤ n - K.m i := by
  have := hc.D_le i; simp only [m]; omega

theorem q_nmem (i : Fin 3) : K.q ∉ K.S i := by
  intro h
  fin_cases i
  · exact K.avoid _ h 0 (K.zero_mem 1) 0 (K.zero_mem 2) ⟨0, by simp⟩
  · exact K.avoid 0 (K.zero_mem 0) _ h 0 (K.zero_mem 2) ⟨0, by simp⟩
  · exact K.avoid 0 (K.zero_mem 0) 0 (K.zero_mem 1) _ h ⟨0, by simp⟩

/-- Lemma w8b-five (e), counting form, with the refinement: if `α_a ≤ q` the hole `q` is not used. -/
theorem ups_le_P_ref {n : ℤ} (hc : K.CutHyp n) {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (hm : 0 ≤ K.m a) (hα : K.aa n a ≤ K.q) :
    ups (K.H n b) (K.H n c) (K.m a) + 1 ≤ K.P n a := by
  have hn := hc.n_nn
  have key : ups (K.H n (j3 a)) (K.H n (k3 a)) (K.m a) + 1 ≤ K.P n a := by
    unfold ups P
    have hsub : ((K.H n (j3 a) + K.H n (k3 a)).filter (fun s => K.m a < s)).image (fun s => s - K.m a)
        ⊆ ((Icc 0 (n - K.m a)) \ K.S a).erase K.q := by
      intro w hw
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hw
      obtain ⟨hs1, hs2⟩ := mem_filter.1 hs
      have hle := FF_le_tt (K := K) (n := n) (i := a) hs1
      have hle2 := FF_le hc (i := a) hs1
      simp only [aa] at hα
      exact mem_erase.2 ⟨by omega, mem_sdiff.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, FF_hole hs1⟩⟩
    have hq : K.q ∈ (Icc 0 (n - K.m a)) \ K.S a :=
      mem_sdiff.2 ⟨mem_Icc.2 ⟨hc.q_nn, q_le_window hc a⟩, q_nmem a⟩
    have := card_le_card hsub
    rw [card_image_of_injective _ (sub_left_injective), card_erase_of_mem hq] at this
    have := card_pos.2 ⟨_, hq⟩
    omega
  rcases others hab hbc hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key
  · rw [ups_comm]; exact key

/-- `u_b(v) = cnt H_b (t_b − v)`. -/
theorem uu_eq (n : ℤ) (i : Fin 3) (v : ℤ) : K.uu n i v = cnt (K.H n i) (K.t n i - v) := rfl

/-- Lemma w8b-five (e): for `v ≤ α_a`, `u_b(v)` is at most the number of sums above `m_a`. -/
theorem uu_le_ups {n : ℤ} (hn : 0 ≤ n) {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {v : ℤ} (hv : v ≤ K.aa n a) : K.uu n b v ≤ ups (K.H n b) (K.H n c) (K.m a) := by
  rw [uu_eq]
  have hnm : K.m a ∉ K.H n b + K.H n c := by rw [← K.FF_eq n hab hbc hac]; exact K.m_nmem n a
  have e := K.aa_eq n hab hbc hac
  exact cnt_le_ups (t_mem hn c) hnm (by omega)

/-- Lemma w8b-five (e): `u_b(α_a) + u_c(α_a) ≤ α_a` (for `α_a ≥ 0`). -/
theorem uu_pair {n : ℤ} {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h0 : 0 ≤ K.aa n a) : K.uu n b (K.aa n a) + K.uu n c (K.aa n a) ≤ K.aa n a := by
  rw [uu_eq, uu_eq]
  have hnm : K.m a ∉ K.H n b + K.H n c := by rw [← K.FF_eq n hab hbc hac]; exact K.m_nmem n a
  have e := K.aa_eq n hab hbc hac
  have := pair_le (fun w hw => le_t hw) (fun w hw => le_t hw) hnm (by omega)
  rw [show K.m a - K.t n c - 1 = K.t n b - K.aa n a by omega,
    show K.m a - K.t n b - 1 = K.t n c - K.aa n a by omega] at this
  omega

end Config

namespace S5

variable {K : Config p} {N : ℤ} (hS : S5 K N)
include hS

theorem n_nn : 0 ≤ N := hS.hc.n_nn
theorem m_pos (i : Fin 3) : 1 ≤ K.m i := by have := hS.long i; simp only [m]; omega

theorem Sg_nn : 0 ≤ K.Sg := by
  have := sg_nonneg hS.hc 0; have := sg_nonneg hS.hc 1; have := sg_nonneg hS.hc 2
  simp only [Sg]; omega

theorem Ap_nn : 0 ≤ K.Ap N := by
  have := Pp_nonneg (K := K) N 0; have := Pp_nonneg (K := K) N 1; have := Pp_nonneg (K := K) N 2
  simp only [Ap]; omega

theorem beta_nn (i : Fin 3) : 0 ≤ K.beta N i := by
  have := d_nonneg (K := K) N (j3 i); have := d_nonneg (K := K) N (k3 i); have := hS.e0 i
  simp only [beta]; omega

theorem Pp_le_Ap (i : Fin 3) : K.Pp N i ≤ K.Ap N := by
  have := Pp_nonneg (K := K) N 0; have := Pp_nonneg (K := K) N 1; have := Pp_nonneg (K := K) N 2
  fin_cases i <;> simp [Ap] <;> omega

/-- Lemma w8b-five (c), second form: `2h_Y ≥ 1 + P_V + θ_Y` for all `Y, V`. -/
theorem five_c' (Y V : Fin 3) : 1 + K.P N V + K.th N Y ≤ 2 * K.h N Y := by
  have c := five_c hS.hc Y (hS.long Y)
  have a := five_a hS.hc V
  have := sg_nonneg hS.hc V
  have := hS.beta_nn Y
  have := hS.Pp_le_Ap V
  omega

theorem cc_le (i : Fin 3) : K.cc N i ≤ 2 * K.h N i - 2 := by
  have := d_nonneg (K := K) N i; simp only [cc]; omega

theorem ss_eq (i : Fin 3) : K.ss N i = K.t N i - K.cc N i := by simp only [ss, cc]; ring

/-- Lemma w8b-five (g). -/
theorem five_g' (i : Fin 3) (b : ℤ) (hb0 : 0 ≤ b) (hbY : K.aa N (j3 i) ≤ b) (hbZ : K.aa N (k3 i) ≤ b)
    (hbt : b ≤ K.t N i) : b - 2 * K.uu N i b ≤ K.ss N i := by
  have := hS.path i (K.t N i - b) (by omega) (by omega) (by omega)
  rw [uu_eq, ss_eq hS]; linarith

/-- Lemma w8b-five (g) with the other two indices in any order. -/
theorem five_g'' {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (v : ℤ) (hv0 : 0 ≤ v)
    (hb : K.aa N b ≤ v) (hc' : K.aa N c ≤ v) (hvt : v ≤ K.t N a) : v - 2 * K.uu N a v ≤ K.ss N a := by
  rcases others hab hbc hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hS.five_g' a v hv0 hb hc' hvt
  · exact hS.five_g' a v hv0 hc' hb hvt

/-- The path bound with the other two indices in any order. -/
theorem path' {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (v : ℤ) (hv0 : 0 ≤ v)
    (hb : v ≤ K.t N a - K.aa N b) (hc' : v ≤ K.t N a - K.aa N c) :
    K.cc N a ≤ v + 2 * cnt (K.H N a) v := by
  rcases others hab hbc hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hS.path a v hv0 hb hc'
  · exact hS.path a v hv0 hc' hb

theorem five_d' {b c : Fin 3} (hbc : b ≠ c) : ¬ (K.th N b = 0 ∧ K.th N c = 0) := by
  have hd := five_d hS.hc (by have := hS.q2; omega) hS.long hS.e0 hS.np
  rcases (show c = j3 b ∨ b = j3 c by fin_cases b <;> fin_cases c <;> simp_all [j3] <;> decide)
    with rfl | rfl
  · exact hd b
  · exact fun h => hd c ⟨h.2, h.1⟩

/-- **Lemma w8b-primary** for a configuration: if `α_a` is the largest, `χ ≥ 0`. -/
theorem primary_cfg (hI : IntegerLemma) {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hb : K.aa N b ≤ K.aa N a) (hc' : K.aa N c ≤ K.aa N a) :
    0 ≤ 2 * K.P N a - K.aa N a + 2 * (K.ss N b + K.ss N c) := by
  have hn := hS.n_nn
  have e := K.aa_eq N hab hbc hac
  have hnm : K.m a ∉ K.H N b + K.H N c := by rw [← K.FF_eq N hab hbc hac]; exact K.m_nmem N a
  have side : ∀ i, (0 : ℤ) ∈ K.H N i ∧ (∀ w ∈ K.H N i, 0 ≤ w) ∧ K.t N i ∈ K.H N i ∧
      ∀ w ∈ K.H N i, w ≤ K.t N i := fun i =>
    ⟨zero_mem_H hn i, fun w hw => H_nonneg hw, t_mem hn i, fun w hw => le_t hw⟩
  have c1 : 1 + K.P N a + K.th N b ≤ 2 * ((K.H N b).card : ℤ) := hS.five_c' b a
  have c2 : 1 + K.P N a + K.th N c ≤ 2 * ((K.H N c).card : ℤ) := hS.five_c' c a
  have ax : Primary.PAx (K.H N b) (K.H N c) (K.t N b) (K.t N c) (K.m a) (K.P N a) (K.cc N b)
      (K.cc N c) (K.th N b) (K.th N c) := by
    refine ⟨side b, side c, hS.m_pos a, hnm, ups_le_P' hS.hc hab hbc hac (by have := hS.m_pos a; omega),
      hS.cc_le b, hS.cc_le c, fun v h0 hv => ?_, fun v h0 hv => ?_, c1, c2, th_nonneg hn b,
      th_nonneg hn c, hS.five_d' hbc⟩
    · rw [← e] at hv
      have := le_max_left 0 (K.aa N a); have := le_max_right 0 (K.aa N a)
      exact hS.path' hab.symm hac hbc v h0 (by omega) (by omega)
    · rw [← e] at hv
      have := le_max_left 0 (K.aa N a); have := le_max_right 0 (K.aa N a)
      exact hS.path' hac.symm hab hbc.symm v h0 (by omega) (by omega)
  have := Primary.primary hI ax
  rw [ss_eq hS, ss_eq hS, e]; linarith

end S5

end BridgePlan.HalfB
