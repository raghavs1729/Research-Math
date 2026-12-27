import P.Bridge.HalfA.Gap2
import P.Bridge.HalfA.Weak

-- ===== GapCut =====

/-!
# The cut facts from aligned blocks (HIGHGAP l.21–27, finite form)

`BlockData c N j`: for every `t ∈ [1, N]` there are `t`-aligned two-block windows `[e − t, e + t)`
(essentially empty: fewer than `t/20` points of `S_j`) and `[f, f + 2t)` (essentially full: fewer than
`t/20` missing) inside `I_j`, `e + t ≤ f`. With `3 R_i ≤ N` (`R_i` the right side of `block_bound`),
the cut is exact (`Sparse`), `ε_i ≥ 0`, and `ε_i ≥ 1` for non-initial `H_i`.
-/

open Finset

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

def BlockData (c : LiftCfg p) (N : ℤ) (j : Fin 3) : Prop :=
  ∀ t, 1 ≤ t → t ≤ N → ∃ e f, t ∣ f - e ∧ e + t ≤ f ∧ 0 ≤ e - t ∧ N - c.m j + 1 ≤ e - t ∧
    f + 2 * t - 1 ≤ c.L j - N - 1 ∧
    20 * (((Icc (e - t) (e + t - 1)).filter (· ∈ c.S j)).card : ℤ) < t ∧
    20 * (((Icc f (f + 2 * t - 1)).filter (· ∉ c.S j)).card : ℤ) < t

/-- The right side of `block_bound` for `X = i`. -/
def Rb (c : LiftCfg p) (i : Fin 3) : ℤ :=
  max c.q' (c.L (i + 1)) + 1 + max 0 (c.q - (c.L i + c.L (i + 1) - p)) - c.sz (i + 1) - c.sz (i + 2)

theorem filter_mono_card (S : Finset ℤ) (P : ℤ → Prop) [DecidablePred P] {a b a' b' : ℤ}
    (h1 : a' ≤ a) (h2 : b ≤ b') : ((Icc a b).filter P).card ≤ ((Icc a' b').filter P).card :=
  card_le_card (filter_subset_filter _ (Icc_subset_Icc h1 h2))

theorem sparse_of_blocks (hN : c.Cut N) (hB : ∀ j, c.BlockData N j) (hR : ∀ i, 3 * c.Rb i ≤ N) :
    c.Sparse N := by
  intro i v hv
  have hv' := hv
  simp only [defic, mem_filter, mem_image] at hv'
  obtain ⟨⟨x, hx, hxv⟩, hv0, hvN⟩ := hv'
  by_cases h0 : v = 0
  · subst h0; have := hN.hDnn 0; have := hN.hD 0; have := aa_nonneg (c := c); omega
  obtain ⟨e, f, hdiv, hef, he0, -, hf, hE, hF⟩ := hB (i + 1) v (by omega) hvN
  have hq' : c.q' = c.L i + c.L (i + 1) + c.L (i + 2) - p - c.q := by
    unfold q' P; fin_cases i <;> simp <;> ring
  have hbb := block_bound i (i + 1) (i + 2) (distinct3 i).1 (distinct3 i).2.1 (distinct3 i).2.2 hq'
    (t := v) (e := e) (f := f) (by omega) (by rwa [show c.L i - v = x by omega]) hdiv hef (by omega)
    (by have := hN.hL (i + 1); omega)
  have a1 := filter_mono_card (c.S (i + 1)) (· ∉ c.S (i + 1)) (a := f) (b := f + v - 1) (a' := f)
    (b' := f + 2 * v - 1) le_rfl (by omega)
  have a2 := filter_mono_card (c.S (i + 1)) (· ∈ c.S (i + 1)) (a := e) (b := e + v - 1) (a' := e - v)
    (b' := e + v - 1) (by omega) le_rfl
  have hR' := hR i
  unfold Rb sz at hR'
  have : (((Icc f (f + v - 1)).filter (· ∉ c.S (i + 1))).card : ℤ) ≤
      ((Icc f (f + 2 * v - 1)).filter (· ∉ c.S (i + 1))).card := by exact_mod_cast a1
  have : (((Icc e (e + v - 1)).filter (· ∈ c.S (i + 1))).card : ℤ) ≤
      ((Icc (e - v) (e + v - 1)).filter (· ∈ c.S (i + 1))).card := by exact_mod_cast a2
  omega

theorem init_of_card {H : Finset ℤ} {t : ℤ} (h0 : 0 ≤ t) (hH : H ⊆ Icc 0 t) (hc : t + 1 ≤ (H.card : ℤ)) :
    H = Icc 0 t := by
  apply eq_of_subset_of_card_le hH
  rw [Int.card_Icc]; omega

theorem cut_paths (hN : c.Cut N) (hB : ∀ j, c.BlockData N j) (i : Fin 3) :
    0 ≤ c.eps N i ∧ (¬ c.Init N i → 1 ≤ c.eps N i) := by
  classical
  have hne : (c.defic i 0 N).Nonempty := ⟨0, zero_mem_defic hN i⟩
  set t := (c.defic i 0 N).max' hne
  have htH : t ∈ c.defic i 0 N := max'_mem _ hne
  have hmax : ∀ s ∈ c.defic i 0 N, s ≤ t := fun s hs => le_max' _ _ hs
  have hrange : ∀ s ∈ c.defic i 0 N, 0 ≤ s ∧ s ≤ N := fun s hs => by
    simp only [defic, mem_filter] at hs; exact hs.2
  have ht0 := (hrange t htH).1
  have htN := (hrange t htH).2
  have hsub : c.defic i 0 N ⊆ Icc 0 t := fun s hs => mem_Icc.2 ⟨(hrange s hs).1, hmax s hs⟩
  have hht : c.hc N i ≤ t + 1 := by
    have := card_le_card hsub; rw [Int.card_Icc] at this; unfold hc; omega
  have hinit : t + 1 ≤ c.hc N i → c.Init N i := fun h => by
    unfold Init; rw [init_of_card ht0 hsub h]; congr 1; omega
  by_cases ht : t = 0
  · have hI : c.Init N i := hinit (by
      have := card_pos.2 hne; unfold hc; omega)
    have := path_count hN i (c.L (i + 1)) (c.L_mem (i + 1)) (fun s hs hs0 => absurd (hmax s hs) (by
      have := (hrange s hs).1; omega))
    exact ⟨by unfold eps; omega, fun h => absurd hI h⟩
  obtain ⟨e, f, hdiv, hef, he0, hlo, hhi, hE, hF⟩ := hB (i + 1) t (by omega) htN
  set u := ((Icc f (f + 2 * t - 1)).filter (· ∉ c.S (i + 1))).card
  set w := ((Icc (e - t) (e + t - 1)).filter (· ∈ c.S (i + 1))).card
  have aF1 : ((Icc (f + t) (f + 2 * t - 1)).filter (· ∉ c.S (i + 1))).card ≤ u :=
    filter_mono_card (c.S (i + 1)) _ (by omega) le_rfl
  have aF2 : ((Icc f (f + t - 1)).filter (· ∉ c.S (i + 1))).card ≤ u :=
    filter_mono_card (c.S (i + 1)) _ le_rfl (by omega)
  have aE1 : ((Icc e (e + t - 1)).filter (· ∈ c.S (i + 1))).card ≤ w :=
    filter_mono_card (c.S (i + 1)) _ (by omega) le_rfl
  have aE2 : ((Icc (e - t) (e - 1)).filter (· ∈ c.S (i + 1))).card ≤ w :=
    filter_mono_card (c.S (i + 1)) _ le_rfl (by omega)
  have hh : c.hc N i = (c.defic i 0 N).card := rfl
  by_cases hlarge : (u : ℤ) + 2 < c.hc N i ∧ 2 * (w : ℤ) + 1 ≤ c.hc N i
  · have hd := dd_ge_max i (t := t) (f := f) (e := e) (by omega) htH hmax hdiv hef (by omega) hhi
      (by have : (((Icc (f + t) (f + 2 * t - 1)).filter (· ∉ c.S (i + 1))).card : ℤ) ≤ u := by
            exact_mod_cast aF1
          omega)
      (by have : (((Icc e (e + t - 1)).filter (· ∈ c.S (i + 1))).card : ℤ) ≤ w := by exact_mod_cast aE1
          have : (((Icc (e - t) (e - 1)).filter (· ∈ c.S (i + 1))).card : ℤ) ≤ w := by exact_mod_cast aE2
          omega)
    refine ⟨by unfold eps; omega, fun hn => ?_⟩
    have : c.hc N i ≤ t := by
      by_contra h; exact hn (hinit (by omega))
    unfold eps; omega
  · have hd := dd_ge_good (N := N) i (t := t) (f := f) (e := e) (by omega) htH hdiv hef (by omega)
      (by omega)
    have b1 : (((Icc f (f + t - 1)).filter (· ∉ c.S (i + 1))).card : ℤ) ≤ u := by exact_mod_cast aF2
    have b2 : (((Icc e (e + t - 1)).filter (· ∈ c.S (i + 1))).card : ℤ) ≤ w := by exact_mod_cast aE1
    refine ⟨by unfold eps; omega, fun hn => ?_⟩
    have : c.hc N i ≤ t := by
      by_contra h; exact hn (hinit (by omega))
    unfold eps; omega

end LiftCfg

end BridgePlan.HalfA

namespace BridgePlan.HalfA

open LowDensity

/-- **HIGHGAP, finite form** (l.13–63): a lifted extremal failure (`r ≥ 10`) with a cut `N`
(`3 R_i ≤ N`), aligned block data and interval data on every side, and at least four run starts on
every side (RUNTHREE), is impossible. -/
theorem highgap_finite (hL3 : LossGeThreeStmt) {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}
    (hE : Extremal A B C) (c : LiftCfg p) (hc : c.IsLiftOf (side A B C)) (hr : 10 ≤ trioR A B C)
    (N : ℤ) (hN : c.Cut N) (hB : ∀ j, c.BlockData N j) (hR : ∀ i, 3 * c.Rb i ≤ N)
    (hdata : ∀ j, ∃ a b z, c.IntData N j a b z) (hruns : ∀ j, 4 ≤ zruns (c.S j) 1) : False := by
  have hsp := LiftCfg.sparse_of_blocks hN hB hR
  have hpath : ∀ i, 0 ≤ c.eps N i := fun i => (LiftCfg.cut_paths hN hB i).1
  have hnc : ∀ i, ¬ c.Init N i → 1 ≤ c.eps N i := fun i => (LiftCfg.cut_paths hN hB i).2
  rcases lt_trichotomy c.q 0 with hq | hq | hq
  · exact highgap_neg_contra hL3 hE c hc hr N hN hsp hq hpath hnc hdata hruns
  · exact c.avoid 0 (c.zero_mem 0) 0 (c.zero_mem 1) 0 (c.zero_mem 2) ⟨0, by rw [hq]; ring⟩
  · exact highgap_pos_contra hL3 hE c hc hr N hN hsp hq hpath hnc hdata

end BridgePlan.HalfA

-- ===== LiftRuns =====

/-!
# Four run starts on every lifted side (RUNTHREE through block B2)

`FourRunsStmt` and `RunsLeStmt` give the four-run bound and the comparison of run counts
under reduction. `lift_runs`: every side of a lift of an
extremal failure has at least four ordinary run starts, `zruns (S j) 1 ≥ 4`.
-/

namespace BridgePlan.HalfA

open LowDensity Finset

/-- B2 `four_runs` (statement). -/
def FourRunsStmt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)), Extremal A B C → 10 ≤ trioR A B C →
    ∀ d : ZMod p, d ≠ 0 → 4 ≤ runs A d

/-- B2 `runs_le_zruns`. -/
def RunsLeStmt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X' : Finset ℤ) (n : ℕ), n < p → (∀ x ∈ X', 0 ≤ x ∧ x ≤ n) →
    ∀ d : ℕ, 1 ≤ d → d ≤ n → runs (X'.image (fun z : ℤ => (z : ZMod p))) (d : ZMod p) ≤ zruns X' d

theorem lift_runs (hF : FourRunsStmt) (hR : RunsLeStmt) {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}
    (hE : Extremal A B C) (hr : 10 ≤ trioR A B C) (c : LiftCfg p) (hc : c.IsLiftOf (side A B C))
    (j : Fin 3) : 4 ≤ zruns (c.S j) 1 := by
  classical
  obtain ⟨k, hk⟩ := extremal_pair hE (j + 1) j (LiftCfg.fin3_ne1 j)
  have hj := extremal_rot (extremal_rot hk)
  obtain ⟨d, hd, t, hX, -⟩ := hc
  have h4 := hF p _ _ _ hj (hr.trans (hE.least _ _ _ hj.bad)) d hd
  set Y := (c.S j).image (fun z : ℤ => (z : ZMod p))
  set ψ : ZMod p → ZMod p := fun y => d * y + t j
  have hψ : Function.Injective ψ := fun a b h => by
    simp only [ψ] at h
    exact mul_left_cancel₀ hd (by linear_combination h)
  have hside : side A B C j = Y.image ψ := by
    rw [hX j, image_image]; rfl
  have hsub : (side A B C j).filter (fun x => x - d ∉ side A B C j) ⊆
      (Y.filter (fun y => y - 1 ∉ Y)).image ψ := by
    intro x hx
    rw [hside, mem_filter, mem_image] at hx
    obtain ⟨⟨y, hy, rfl⟩, hn⟩ := hx
    refine mem_image.2 ⟨y, mem_filter.2 ⟨hy, fun hy1 => hn (mem_image.2 ⟨y - 1, hy1, ?_⟩)⟩, rfl⟩
    simp only [ψ]; ring
  have h1 : runs (side A B C j) d ≤ runs Y 1 := by
    unfold runs
    exact (card_le_card hsub).trans card_image_le
  have hYc : Y.card ≤ (c.S j).card := card_image_le
  have hrY : runs Y 1 ≤ Y.card := card_filter_le _ _
  have hSc : ((c.S j).card : ℤ) ≤ c.L j + 1 := by
    have := card_le_card (show c.S j ⊆ Icc 0 (c.L j) from fun x hx => mem_Icc.2 (c.sub j x hx))
    rw [Int.card_Icc] at this; omega
  have hL3 : 3 ≤ c.L j := by
    have : (4 : ℤ) ≤ (c.S j).card := by exact_mod_cast h4.trans (h1.trans (hrY.trans hYc))
    omega
  have h2 := hR p (c.S j) (c.L j).toNat (by have := c.L_lt j; omega)
    (fun x hx => by have := c.sub j x hx; omega) 1 le_rfl (by omega)
  simp only [Nat.cast_one] at h2
  exact h4.trans (h1.trans h2)

end BridgePlan.HalfA

-- ===== GapAverage =====

/-!
# Good groups by averaging, and block data from two intervals (HIGHGAP l.23, "by averaging
consecutive blocks")

`good_group`: among `M` consecutive groups of length `g` some group has `20 · #P < t` if the whole
range has `20 · #P < M t`. `blockData_of_intervals`: an essentially empty `[lo_E, hi_E]` and an
essentially full `[lo_F, hi_F]` above it, inside `I_j` (`40 · count + 4N + 2 ≤ length`), give
`BlockData` and `IntData` for side `j`.
-/

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

theorem Ico_split_card (P : ℤ → Prop) [DecidablePred P] {a m b : ℤ} (h1 : a ≤ m) (h2 : m ≤ b) :
    ((Ico a b).filter P).card = ((Ico a m).filter P).card + ((Ico m b).filter P).card := by
  rw [← card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive a m b)),
    ← filter_union, Ico_union_Ico_eq_Ico h1 h2]

theorem good_group (P : ℤ → Prop) [DecidablePred P] (a g t : ℤ) (M : ℕ) (hg : 0 ≤ g)
    (h : 20 * (((Ico a (a + M * g)).filter P).card : ℤ) < M * t) :
    ∃ k : ℕ, k < M ∧ 20 * (((Ico (a + k * g) (a + k * g + g)).filter P).card : ℤ) < t := by
  by_contra hcon
  push Not at hcon
  have key : ∀ m : ℕ, m ≤ M → (m : ℤ) * t ≤ 20 * (((Ico a (a + m * g)).filter P).card : ℤ) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hcon m (by omega)
      have hs := Ico_split_card P (a := a) (m := a + m * g) (b := a + ((m + 1 : ℕ) : ℤ) * g)
        (by nlinarith) (by push_cast; nlinarith)
      rw [show a + (m : ℤ) * g + g = a + ((m + 1 : ℕ) : ℤ) * g by push_cast; ring] at h2
      push_cast at hs h2 ⊢
      have : (((Ico a (a + ((m : ℤ) + 1) * g)).filter P).card : ℤ) =
          ((Ico a (a + m * g)).filter P).card + ((Ico (a + m * g) (a + ((m : ℤ) + 1) * g)).filter P).card := by
        exact_mod_cast hs
      linarith
  have := key M le_rfl
  linarith

theorem Icc_eq_Ico' (a b : ℤ) : Icc a b = Ico a (b + 1) := by ext x; simp only [mem_Icc, mem_Ico]; omega

/-- A good group of length `2t` inside `[lo, hi]` on the grid `a + 2tℤ` (`a ≤ lo < a + 2t`). -/
theorem good_in (P : ℤ → Prop) [DecidablePred P] {lo hi a t : ℤ} (ht : 1 ≤ t) (ha1 : a ≤ lo)
    (ha2 : lo < a + 2 * t) (hlen' : 40 * (((Icc lo hi).filter P).card : ℤ) + 6 * t ≤ hi - lo + 1) :
    ∃ k : ℤ, lo ≤ a + 2 * t * k ∧ a + 2 * t * k + 2 * t - 1 ≤ hi ∧
      20 * (((Icc (a + 2 * t * k) (a + 2 * t * k + 2 * t - 1)).filter P).card : ℤ) < t := by
  -- start at the first grid point `≥ lo`
  set a1 := if a = lo then a else a + 2 * t
  have h1 : lo ≤ a1 ∧ a1 < lo + 2 * t ∧ ∃ k0 : ℤ, a1 = a + 2 * t * k0 := by
    simp only [a1]; split_ifs with h
    · exact ⟨by omega, by omega, 0, by ring⟩
    · exact ⟨by omega, by omega, 1, by ring⟩
  obtain ⟨hl1, hl2, k0, hk0⟩ := h1
  set M : ℕ := ((hi + 1 - a1) / (2 * t)).toNat
  have hM1 : (M : ℤ) * (2 * t) ≤ hi + 1 - a1 := by
    have h0 : 0 ≤ (hi + 1 - a1) / (2 * t) := Int.ediv_nonneg (by omega) (by omega)
    simp only [M]; rw [Int.toNat_of_nonneg h0]
    exact Int.ediv_mul_le _ (by omega)
  have hM2 : hi + 1 - a1 < ((M : ℤ) + 1) * (2 * t) := by
    have h0 : 0 ≤ (hi + 1 - a1) / (2 * t) := Int.ediv_nonneg (by omega) (by omega)
    simp only [M]; rw [Int.toNat_of_nonneg h0]
    have := Int.lt_ediv_add_one_mul_self (hi + 1 - a1) (show 0 < 2 * t by omega)
    linarith
  have hsub : ((Ico a1 (a1 + M * (2 * t))).filter P).card ≤ ((Icc lo hi).filter P).card := by
    rw [Icc_eq_Ico']; exact card_le_card (filter_subset_filter _ (Ico_subset_Ico hl1 (by omega)))
  obtain ⟨k, hkM, hk⟩ := good_group P a1 (2 * t) t M (by omega) (by
    have : (((Ico a1 (a1 + M * (2 * t))).filter P).card : ℤ) ≤ ((Icc lo hi).filter P).card := by
      exact_mod_cast hsub
    nlinarith)
  refine ⟨k0 + k, by nlinarith, ?_, ?_⟩
  · have : ((k : ℕ) : ℤ) + 1 ≤ M := by exact_mod_cast hkM
    nlinarith
  · rw [Icc_eq_Ico', show a + 2 * t * (k0 + k) = a1 + k * (2 * t) by rw [hk0]; ring,
      show a1 + k * (2 * t) + 2 * t - 1 + 1 = a1 + k * (2 * t) + 2 * t by ring]
    exact hk

end LiftCfg

end BridgePlan.HalfA

namespace BridgePlan.HalfA

namespace LiftCfg

open Finset

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

theorem blockData_of_intervals (j : Fin 3) {loE hiE loF hiF : ℤ} (hN0 : 0 ≤ N)
    (h0 : 0 ≤ loE) (hlo : N - c.m j + 1 ≤ loE) (hEF : hiE < loF) (hhi : hiF ≤ c.L j - N - 1)
    (hE : 40 * (((Icc loE hiE).filter (· ∈ c.S j)).card : ℤ) + 6 * N + 2 ≤ hiE - loE + 1)
    (hF : 40 * (((Icc loF hiF).filter (· ∉ c.S j)).card : ℤ) + 8 * N + 2 ≤ hiF - loF + 1) :
    c.BlockData N j ∧ ∃ a b z, c.IntData N j a b z := by
  classical
  constructor
  · intro t ht1 htN
    obtain ⟨kE, hk1, hk2, hk3⟩ := good_in (· ∈ c.S j) (lo := loE) (hi := hiE) (a := loE) ht1 le_rfl
      (by omega) (by omega)
    -- grid point at or just below `loF`
    set q0 := (loF - loE) / (2 * t)
    have hq1 : q0 * (2 * t) ≤ loF - loE := Int.ediv_mul_le _ (by omega)
    have hq2 : loF - loE < (q0 + 1) * (2 * t) := by
      have := Int.lt_ediv_add_one_mul_self (loF - loE) (show 0 < 2 * t by omega); linarith
    obtain ⟨kF, hf1, hf2, hf3⟩ := good_in (· ∉ c.S j) (lo := loF) (hi := hiF) (a := loE + 2 * t * q0) ht1
      (by linarith) (by linarith) (by
        have : (0 : ℤ) ≤ ((Icc loF hiF).filter (· ∉ c.S j)).card := Int.natCast_nonneg _
        omega)
    refine ⟨loE + 2 * t * kE + t, loE + 2 * t * q0 + 2 * t * kF, ⟨2 * (q0 + kF - kE) - 1, by ring⟩,
      by omega, by omega, by omega, by omega, ?_, ?_⟩
    · rw [show loE + 2 * t * kE + t - t = loE + 2 * t * kE by ring,
        show loE + 2 * t * kE + t + t - 1 = loE + 2 * t * kE + 2 * t - 1 by ring]
      exact hk3
    · exact hf3
  · have hne : ((Icc loF hiF).filter (· ∈ c.S j)).Nonempty := by
      rw [← card_pos]
      have := card_filter_add_card_filter_not (s := Icc loF hiF) (· ∈ c.S j)
      have hI : ((Icc loF hiF).card : ℤ) = hiF - loF + 1 := by rw [Int.card_Icc]; omega
      have : (0 : ℤ) ≤ ((Icc loF hiF).filter (· ∉ c.S j)).card := Int.natCast_nonneg _
      omega
    obtain ⟨z, hz⟩ := hne
    rw [mem_filter, mem_Icc] at hz
    refine ⟨loE, hiE, z, hlo, by omega, hz.2, by omega, by omega, by omega⟩

end LiftCfg

end BridgePlan.HalfA

-- ===== GapSeq =====

/-!
# HIGHGAP along the ultrafilter (interface statement `HighGapStmt`)

At one index with all estimates at `ε = μ/10⁴` (`μ` the least margin of the given intervals): the cut
`N = 30 W` is a `Cut` with `3 R_i ≤ N` (`R_i ≤ 8W`), the integer intervals inside `(α p, β p)` and
`[γ p, δ p]` give `BlockData` and `IntData`, every side has four run starts (B2), and
`highgap_finite` gives the contradiction. Inputs: 1.5(c) (`DiamPairStmt`), 2.3 (`LossGeThreeStmt`),
B2 (`FourRunsStmt`, `RunsLeStmt`).
-/

open Finset Filter

namespace BridgePlan.HalfA

open LowDensity

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p}

theorem Rb_le (he : ∀ i, 0 ≤ c.ee i) (hD : ∀ i, 0 ≤ c.D i) (i : Fin 3) : c.Rb i ≤ 8 * c.W := by
  have hq' : c.q' = c.L i + c.L (i + 1) + c.L (i + 2) - p - c.q := by
    unfold q' P; fin_cases i <;> simp <;> ring
  have hD1 := c.D_eq (i + 1); rw [fin3_11, fin3_12] at hD1
  have hD2 := c.D_eq (i + 2); rw [fin3_21, fin3_22] at hD2
  have hEi := c.E_eq i
  have hmx : |c.E i| ≤ c.W - 1 - |c.q| := by
    have hk : |c.E i| ≤ max |c.E 0| (max |c.E 1| |c.E 2|) := by
      fin_cases i
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    unfold W; omega
  have a1 := Da_le_3W he (i + 1); have a2 := Da_le_3W he (i + 2)
  have h0 := aa_nonneg (c := c)
  have hD1' := hD (i + 1); have hD2' := hD (i + 2)
  have hq1 := le_abs_self c.q; have hq2 := neg_abs_le c.q
  have hE1 := neg_abs_le (c.E i)
  have m1 : max c.q' (c.L (i + 1)) ≤ c.L (i + 1) + c.D (i + 1) + |c.q| := max_le (by omega) (by omega)
  have m2 : max 0 (c.q - (c.L i + c.L (i + 1) - p)) ≤ |c.q| := max_le (abs_nonneg _) (by omega)
  unfold Rb
  omega

end LiftCfg

end BridgePlan.HalfA

namespace BridgePlan.HalfA

open LowDensity

theorem filter_open_eq (S : Finset ℤ) (a b : ℝ) :
    (Icc (⌊a⌋ + 1) (⌈b⌉ - 1)).filter (· ∈ S) = S.filter (fun x : ℤ => a < (x : ℝ) ∧ (x : ℝ) < b) := by
  ext x
  simp only [mem_filter, mem_Icc]
  have h1 : ⌊a⌋ + 1 ≤ x ↔ a < (x : ℝ) := by rw [← Int.floor_lt]; omega
  have h2 : x ≤ ⌈b⌉ - 1 ↔ (x : ℝ) < b := by rw [← Int.lt_ceil]; omega
  rw [h1, h2]; tauto

theorem sdiff_eq_filter' (s S : Finset ℤ) : s \ S = s.filter (· ∉ S) := by
  ext x; simp

theorem side_data {p : ℕ} (cc : LiftCfg p) (N : ℤ) (j : Fin 3) (a1 b1 g1 d1 X Y : ℝ) (hN0 : 0 ≤ N)
    (hpos : 0 ≤ a1) (hlo : (N : ℝ) - cc.m j ≤ a1) (hbg : b1 ≤ g1) (hhi : d1 ≤ cc.L j - N - 1)
    (hcE : (((Icc (⌊a1⌋ + 1) (⌈b1⌉ - 1)).filter (· ∈ cc.S j)).card : ℝ) ≤ X)
    (hlenE : 40 * X + 6 * N + 2 ≤ b1 - a1 - 1)
    (hcF : (((Icc ⌈g1⌉ ⌊d1⌋).filter (· ∉ cc.S j)).card : ℝ) ≤ Y)
    (hlenF : 40 * Y + 8 * N + 2 ≤ d1 - g1 - 1) :
    cc.BlockData N j ∧ ∃ a b z, cc.IntData N j a b z := by
  have fa := Int.floor_le a1; have fa' := Int.lt_floor_add_one a1
  have cb := Int.le_ceil b1; have cb' := Int.ceil_lt_add_one b1
  have cg := Int.le_ceil g1; have cg' := Int.ceil_lt_add_one g1
  have fd := Int.floor_le d1; have fd' := Int.lt_floor_add_one d1
  refine LiftCfg.blockData_of_intervals (loE := ⌊a1⌋ + 1) (hiE := ⌈b1⌉ - 1) (loF := ⌈g1⌉) (hiF := ⌊d1⌋)
    j hN0 ?_ ?_ ?_ ?_ ?_ ?_
  · have := Int.floor_nonneg.2 hpos; omega
  · have : N - cc.m j ≤ ⌊a1⌋ := Int.le_floor.2 (by push_cast; exact hlo)
    omega
  · have : ⌈b1⌉ ≤ ⌈g1⌉ := Int.ceil_mono hbg
    omega
  · have : ((⌊d1⌋ : ℤ) : ℝ) ≤ ((cc.L j - N - 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((40 * (((Icc (⌊a1⌋ + 1) (⌈b1⌉ - 1)).filter (· ∈ cc.S j)).card : ℤ) + 6 * N + 2 : ℤ) : ℝ)
        ≤ ((⌈b1⌉ - 1 - (⌊a1⌋ + 1) + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · have : ((40 * (((Icc ⌈g1⌉ ⌊d1⌋).filter (· ∉ cc.S j)).card : ℤ) + 8 * N + 2 : ℤ) : ℝ)
        ≤ ((⌊d1⌋ - ⌈g1⌉ + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this

/-- **HIGHGAP** (interface statement), from 1.5(c), 2.3 and B2 (`four_runs`, `runs_le_zruns`). -/
theorem highGap_proved (hdp : DiamPairStmt) (hL3 : LossGeThreeStmt) (hFR : FourRunsStmt)
    (hRL : RunsLeStmt) : HighGapStmt := by
  intro F c hS α β γ δ hord hemp hful
  -- margins of the intervals
  set mg : Fin 3 → ℝ := fun i => min (α i) (min (β i - α i) (min (δ i - γ i) (1 / 2 - δ i))) with hmg
  have hmg0 : ∀ i, 0 < mg i := fun i => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hord i
    simp only [hmg]
    exact lt_min h1 (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  set μ := min (mg 0) (min (mg 1) (mg 2)) with hμdef
  have hμ : 0 < μ := lt_min (hmg0 0) (lt_min (hmg0 1) (hmg0 2))
  have hμm : ∀ i, μ ≤ mg i := fun i => by
    fin_cases i
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hμi : ∀ i, μ ≤ α i ∧ μ ≤ β i - α i ∧ μ ≤ δ i - γ i ∧ μ ≤ 1 / 2 - δ i := fun i => by
    have h := hμm i
    simp only [hmg] at h
    refine ⟨le_trans h (min_le_left _ _), le_trans h (le_trans (min_le_right _ _) (min_le_left _ _)),
      le_trans h (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))),
      le_trans h (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))⟩
  have hμh : μ ≤ 1 / 2 := by
    have := (hμi 0).1; obtain ⟨_, h2, h3, h4, h5⟩ := hord 0; linarith
  set ε := μ / 10000 with hεdef
  have hε : 0 < ε := by positivity
  have hp_large : ∀ᶠ n in Uf, ⌈(10 ^ 6 : ℝ) / μ⌉₊ ≤ F.p n :=
    Nat.hyperfilter_le_atTop ((eventually_ge_atTop _).mono fun n hn => le_trans hn (F.mono.id_le n))
  have hev := hS.lift.and ((hS.diam ε hε).and ((hS.size ε hε).and ((hS.qsmall ε hε).and
    ((hemp ε hε).and ((hful ε hε).and hp_large)))))
  obtain ⟨n, hlift, hdiam, hsize, hqs, hem, hfu, hpn⟩ := hev.exists
  have := F.fact n
  set p := F.p n with hpdef
  set cc := c n
  have hpR : (10 ^ 6 : ℝ) / μ ≤ p := le_trans (Nat.le_ceil _) (by exact_mod_cast hpn)
  have hμp : (10 ^ 6 : ℝ) ≤ μ * p := by
    rw [div_le_iff₀ hμ] at hpR; linarith [mul_comm μ (p : ℝ)]
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hμp2 : μ * p ≤ p / 2 := by have := mul_le_mul_of_nonneg_right hμh hp0; linarith
  have hp6 : (2 * 10 ^ 6 : ℝ) ≤ p := by linarith
  have hεμ : ε * p = μ * p / 10000 := by rw [hεdef]; ring
  -- real estimates
  have hLr : ∀ i, (p : ℝ) / 2 - ε * p ≤ cc.L i ∧ (cc.L i : ℝ) ≤ p / 2 + ε * p := fun i => by
    have := abs_le.1 (hdiam i); constructor <;> linarith
  have hsr : ∀ i, (p : ℝ) / 4 - ε * p ≤ cc.sz i ∧ (cc.sz i : ℝ) ≤ p / 4 + ε * p := fun i => by
    have := abs_le.1 (hsize i); constructor <;> linarith
  have hqr : |(cc.q : ℝ)| ≤ ε * p := hqs
  have hEr : ∀ i, |(cc.E i : ℝ)| ≤ 3 * ε * p := fun i => by
    have h := cc.E_eq i
    have h' : (cc.E i : ℝ) = cc.L i - p + cc.sz (i + 1) + cc.sz (i + 2) := by exact_mod_cast h
    obtain ⟨a0, b0⟩ := hLr i; obtain ⟨a1, b1⟩ := hsr (i + 1); obtain ⟨a2, b2⟩ := hsr (i + 2)
    rw [h', abs_le]; constructor <;> linarith
  have hWr : (cc.W : ℝ) ≤ 1 + 4 * ε * p := by
    have hW : (cc.W : ℝ) = 1 + |(cc.q : ℝ)| + max |(cc.E 0 : ℝ)| (max |(cc.E 1 : ℝ)| |(cc.E 2 : ℝ)|) := by
      unfold LiftCfg.W; push_cast; rfl
    have : max |(cc.E 0 : ℝ)| (max |(cc.E 1 : ℝ)| |(cc.E 2 : ℝ)|) ≤ 3 * ε * p :=
      max_le (hEr 0) (max_le (hEr 1) (hEr 2))
    rw [hW]; linarith
  -- extremal data
  have hE := F.extremal n
  have hlift' : cc.IsLiftOf (side (F.A n) (F.B n) (F.C n)) := hlift
  have hrr := cc.r_of_lift hlift'
  have hr10 : 10 ≤ trioR (F.A n) (F.B n) (F.C n) := by
    rw [← hrr]
    have : (10 : ℝ) ≤ cc.r := by
      have h : (cc.r : ℝ) = p - cc.sz 0 - cc.sz 1 - cc.sz 2 := by unfold LiftCfg.r; push_cast; ring
      obtain ⟨-, b0⟩ := hsr 0; obtain ⟨-, b1⟩ := hsr 1; obtain ⟨-, b2⟩ := hsr 2
      rw [h]; linarith
    exact_mod_cast this
  have he := (odd_D_of_lift hE cc hlift' (by omega)).2
  have hDnn := cc.D_nonneg_of_lift hdp hE hlift'
  have hW1 : 1 ≤ cc.W := by
    have := abs_nonneg cc.q; have := abs_nonneg (cc.E 0)
    have : |cc.E 0| ≤ max |cc.E 0| (max |cc.E 1| |cc.E 2|) := le_max_left _ _
    unfold LiftCfg.W; omega
  set N : ℤ := 30 * cc.W with hNdef
  have hNr : (N : ℝ) ≤ 30 + 120 * ε * p := by
    have : (N : ℝ) = 30 * cc.W := by simp only [hNdef]; push_cast; ring
    rw [this]; linarith
  have hN0 : 0 ≤ N := by omega
  have hCut : cc.Cut N := {
    hDnn := hDnn
    hD := fun i => by have := LiftCfg.Da_le_3W he i; omega
    hQ := by
      have hQ' : cc.q' = cc.L 0 + cc.L 1 + cc.L 2 - p - cc.q := rfl
      obtain ⟨a0, -⟩ := hLr 0; obtain ⟨a1, -⟩ := hLr 1; obtain ⟨a2, -⟩ := hLr 2
      have hqn := le_abs_self (cc.q : ℝ)
      have key : 2 * (N : ℝ) < (cc.L 0 : ℝ) + cc.L 1 + cc.L 2 - (p : ℝ) - cc.q := by linarith
      rw [hQ']
      exact_mod_cast key
    hL := fun i => by
      have : (N : ℝ) ≤ (cc.L i : ℝ) := by obtain ⟨a0, -⟩ := hLr i; linarith
      exact_mod_cast this }
  have hR : ∀ i, 3 * cc.Rb i ≤ N := fun i => by have := LiftCfg.Rb_le he hDnn i; omega
  -- block and interval data on every side
  have hbd : ∀ j, cc.BlockData N j ∧ ∃ a b z, cc.IntData N j a b z := by
    intro j
    obtain ⟨hα, hβ, hδγ, hδ⟩ := hμi j
    obtain ⟨o1, o2, o3, o4, o5⟩ := hord j
    have hcE : (((Icc (⌊α j * p⌋ + 1) (⌈β j * p⌉ - 1)).filter (· ∈ cc.S j)).card : ℝ) ≤ ε * p := by
      rw [filter_open_eq]; exact hem j
    have hcF : (((Icc ⌈γ j * p⌉ ⌊δ j * p⌋).filter (· ∉ cc.S j)).card : ℝ) ≤ ε * p := by
      rw [← sdiff_eq_filter']; exact hfu j
    have hmj : -cc.m j ≤ |cc.q| := by
      have := hDnn j; have := le_abs_self cc.q
      have h1 : cc.m j = cc.q' - cc.L j := rfl
      have h2 : cc.D j = cc.P - cc.L j := rfl
      have h3 : cc.q' = cc.P - cc.q := rfl
      omega
    have hmjr : -(cc.m j : ℝ) ≤ ε * p := by
      have : ((-cc.m j : ℤ) : ℝ) ≤ ((|cc.q| : ℤ) : ℝ) := by exact_mod_cast hmj
      push_cast at this; linarith
    have hαp : μ * p ≤ α j * p := mul_le_mul_of_nonneg_right hα hp0
    have hβα : μ * p ≤ β j * p - α j * p := by
      have := mul_le_mul_of_nonneg_right hβ hp0; rw [sub_mul] at this; exact this
    have hδγp : μ * p ≤ δ j * p - γ j * p := by
      have := mul_le_mul_of_nonneg_right hδγ hp0; rw [sub_mul] at this; exact this
    have hδp : μ * p ≤ p / 2 - δ j * p := by
      have := mul_le_mul_of_nonneg_right hδ hp0; rw [sub_mul] at this; linarith
    have hβγ : β j * p ≤ γ j * p := mul_le_mul_of_nonneg_right o3 hp0
    obtain ⟨hLj, -⟩ := hLr j
    exact side_data cc N j (α j * p) (β j * p) (γ j * p) (δ j * p) (ε * p) (ε * p) hN0
      (by linarith) (by linarith) hβγ (by linarith) hcE (by linarith) hcF (by linarith)
  exact highgap_finite hL3 hE cc hlift' hr10 N hCut (fun j => (hbd j).1) hR (fun j => (hbd j).2)
    (lift_runs hFR hRL hE hr10 cc hlift')

end BridgePlan.HalfA
