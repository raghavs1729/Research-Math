import P.Bridge.Finite2.Runs3.GoodB4
import P.Bridge.Finite2.Runs3.Inverse

/-!
# Run counts `(3, 3, 3)`: translate exclusions for the pairs `(A, B)` and `(A, C)` (Lemma `w9-align`)

The system `SysB.sysB 3 3 F` carries the lifted runs of `W = -A`, `B`, `C`. The runs of `A` in increasing
order are `-W_2, -W_1, -W_0`: run `n` has start `1 - X_{2-n} - a_{2-n}` and length `a_{2-n}` (`SA`, `LA`;
lift `liftA2`). `diffsAT t k` are the alignment quantities of `A` and the set `t` (`1`: `B`, `2`: `C`) for
the alignment `k`; if they all vanish at the model point, the set `t` is a translate of `A`
(`translate_of_zero`), so the first correction gives `e_t ≥ 1` and the second excludes
`e_A = e_t = 1`, `e_u = 0`, `r ≥ 2` (`u` the third set). Hence every disjunction of `disjAT` holds at the
model point of an admissible trio (`goodAT`). These are the disjunctions `(B4)` of `SysB.disjB4` for the
two other pairs.
-/

open Finset

set_option linter.deprecated false

namespace BridgePlan.Triple3

open LowDensity BridgePlan.Finite2 BridgePlan.Finite2.SysB BridgePlan.Finite2.Cert

variable {p : ℕ} [Fact p.Prime]

/-- Start of run `n` of `A` (increasing order), as a form. -/
def SA (n : ℕ) : Form := sub (sub (one 3 3) (vS 3 3 0 (2 - n))) (vL 3 3 0 (2 - n))
/-- Length of run `n` of `A`. -/
def LA (n : ℕ) : Form := vL 3 3 0 (2 - n)

/-- Alignment quantities of `A` and the set `t` for the alignment `k`. -/
def diffsAT (t k : ℕ) : List Form :=
  ((List.range 3).flatMap fun i =>
    [sub (sub (sub (addF (SA i) (vS 3 3 t k)) (SA 0)) (vS 3 3 t ((i + k) % 3)))
        (smul (((i + k) / 3 : ℕ) : ℤ) (vP 3 3)),
      sub (LA i) (vL 3 3 t ((i + k) % 3))]).filter (fun f => f.any (· != 0))

def dsAT (t k : ℕ) : List (List Form) :=
  (diffsAT t k).flatMap fun v => [[sub (one 3 3) v], [addF (one 3 3) v]]

/-- `e_t ≥ 1` or some alignment quantity is nonzero. -/
def altsAT0 (t k : ℕ) : List (List Form) := [sub (one 3 3) (eF 3 3 t)] :: dsAT t k

/-- `e_t ≥ 2` or `e_u ≥ 1` or `r ≤ 1` or some alignment quantity is nonzero. -/
def altsAT1 (t u k : ℕ) : List (List Form) :=
  [sub (cst 3 3 2) (eF 3 3 t)] :: [sub (one 3 3) (eF 3 3 u)] :: [sub (rF 3 3) (one 3 3)] :: dsAT t k

/-- The translate exclusions for `(A, B)` (`t = 1`) and `(A, C)` (`t = 2`), two per alignment. -/
def disjAT : List (List (List Form)) :=
  ([(1, 2), (2, 1)] : List (ℕ × ℕ)).flatMap fun tu => (List.range 3).flatMap fun k =>
    [altsAT0 tu.1 k, altsAT1 tu.1 tu.2 k]

/-- The lift of `A` whose runs `0, 1, 2` are `-W_2, -W_1, -W_0`. -/
def liftA2 {A : Finset (ZMod p)} (RW : RunLift (A.image (fun x => -x)) 3) : RunLift A 3 :=
  (liftA RW).shift (-2)

theorem liftA2_S {A : Finset (ZMod p)} (RW : RunLift (A.image (fun x => -x)) 3) (n : ℤ) :
    (liftA2 RW).S n = 1 - RW.S (2 - n) - RW.L (2 - n) := by
  show -(RW.S (-(n + -2)) + RW.L (-(n + -2)) - 1) = _
  rw [show -(n + -2) = 2 - n by ring]; ring

theorem liftA2_L {A : Finset (ZMod p)} (RW : RunLift (A.image (fun x => -x)) 3) (n : ℤ) :
    (liftA2 RW).L n = RW.L (2 - n) := by
  show RW.L (-(n + -2)) = _
  rw [show -(n + -2) = 2 - n by ring]

theorem dot_SA (st ln : ℕ → ℕ → ℤ) (q Q P : ℤ) (n : ℕ) :
    dot (SA n) (mpt 3 3 st ln q Q P) = 1 - st 0 (2 - n) - ln 0 (2 - n) := by
  unfold SA
  rw [dot_sub, dot_sub, dot_one, dot_vS (by omega) (show 2 - n < dim 3 3 0 by simp only [dim]; omega),
    dot_vL (by omega) (show 2 - n < dim 3 3 0 by simp only [dim]; omega)]

theorem dot_LA (st ln : ℕ → ℕ → ℤ) (q Q P : ℤ) (n : ℕ) :
    dot (LA n) (mpt 3 3 st ln q Q P) = ln 0 (2 - n) := by
  unfold LA
  rw [dot_vL (by omega) (show 2 - n < dim 3 3 0 by simp only [dim]; omega)]

/-- Vanishing alignment quantities make `X` a translate of `A`. -/
theorem translate_of_zero {A X : Finset (ZMod p)} (RA : RunLift A 3) (RX : RunLift X 3) {k : ℕ}
    (hS : ∀ i : ℕ, i < 3 →
      RA.S i + RX.S k - RA.S 0 - RX.S ((i + k) % 3 : ℕ) - ((i + k) / 3 : ℕ) * p = 0)
    (hL : ∀ i : ℕ, i < 3 → RA.L i - RX.L ((i + k) % 3 : ℕ) = 0) :
    X = A.image (fun x => x + ((RX.S k - RA.S 0 : ℤ) : ZMod p)) := by
  refine translate_of_runs (by norm_num) RA RX k _ (fun i hi => ?_) (fun i hi => ?_)
  · have hz := hS i hi
    have hdec : ((i + k : ℕ) : ℤ) = ((i + k) % 3 : ℕ) + 3 * ((i + k) / 3 : ℕ) := by
      exact_mod_cast (Nat.mod_add_div (i + k) 3).symm
    have := RX.perS_mul (((i + k) % 3 : ℕ) : ℤ) (((i + k) / 3 : ℕ) : ℤ)
    push_cast at hz hdec this ⊢
    rw [hdec, this]; linarith
  · have hz := hL i hi
    have hdec : ((i + k : ℕ) : ℤ) = ((i + k) % 3 : ℕ) + 3 * ((i + k) / 3 : ℕ) := by
      exact_mod_cast (Nat.mod_add_div (i + k) 3).symm
    have := RX.perL_mul (((i + k) % 3 : ℕ) : ℤ) (((i + k) / 3 : ℕ) : ℤ)
    push_cast at hz hdec this ⊢
    rw [hdec, this]; linarith

theorem translate_symm {X Y : Finset (ZMod p)} {τ : ZMod p} (h : X = Y.image (fun x => x + τ)) :
    IsTranslate Y X := by
  refine ⟨-τ, ?_⟩
  rw [h, image_image]; ext z; simp

/-- The two disjunctions of one pair and one alignment. -/
theorem goodAT_one {A B C : Finset (ZMod p)} (hadm : Admissible A B C) (hr1 : 0 ≤ trioR A B C)
    (RW : RunLift (A.image (fun x => -x)) 3) (RB : RunLift B 3) (RC : RunLift C 3) (Q P : ℤ)
    {t u k : ℕ} (htu : (t = 1 ∧ u = 2) ∨ (t = 2 ∧ u = 1)) (hk : k < 3) :
    (∃ A' ∈ altsAT0 t k, Sat A' (mpt 3 3 (stOf RW RB RC) (lnOf RW RB RC) p Q P)) ∧
      (∃ A' ∈ altsAT1 t u k, Sat A' (mpt 3 3 (stOf RW RB RC) (lnOf RW RB RC) p Q P)) := by
  unfold altsAT0 altsAT1
  set x := mpt 3 3 (stOf RW RB RC) (lnOf RW RB RC) p Q P
  have ht3 : t < 3 := by omega
  have hdim : dim 3 3 t = 3 := by rcases htu with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  obtain ⟨h0, h1, h2⟩ := lsum_lnOf RW RB RC (by norm_num : 0 < 3) (by norm_num : 0 < 3)
  have hWA : (A.image (fun x => -x)).card = A.card := card_image_of_injective _ neg_injective
  rw [hWA] at h0
  have hrv : rv 3 3 (lnOf RW RB RC) p = trioR A B C := by unfold rv trioR; rw [h0, h1, h2]
  have hE : ∀ s, s < 3 → dot (eF 3 3 s) x = lsum 3 3 (lnOf RW RB RC) s - trioR A B C - 3 := by
    intro s hs; rw [dot_eF hs]; unfold ev; rw [hrv]
  have hr : dot (rF 3 3) x = trioR A B C := by rw [dot_rF, hrv]
  by_cases hnz : ∃ v ∈ diffsAT t k, dot v x ≠ 0
  · obtain ⟨v, hv, hvx⟩ := hnz
    have hmem : ∃ A' ∈ dsAT t k, Sat A' x := by
      rcases lt_or_gt_of_ne hvx with hlt | hgt
      · refine ⟨[addF (one 3 3) v], List.mem_flatMap.2 ⟨v, hv, by simp⟩, Sat.singleton ?_⟩
        rw [dot_addF, dot_one]; omega
      · refine ⟨[sub (one 3 3) v], List.mem_flatMap.2 ⟨v, hv, by simp⟩, Sat.singleton ?_⟩
        rw [dot_sub, dot_one]; omega
    obtain ⟨A', hA', hsat⟩ := hmem
    exact ⟨⟨A', List.mem_cons_of_mem _ hA', hsat⟩,
      ⟨A', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hA')), hsat⟩⟩
  push Not at hnz
  have hall : ∀ v ∈ ((List.range 3).flatMap fun i =>
      [sub (sub (sub (addF (SA i) (vS 3 3 t k)) (SA 0)) (vS 3 3 t ((i + k) % 3)))
          (smul (((i + k) / 3 : ℕ) : ℤ) (vP 3 3)),
        sub (LA i) (vL 3 3 t ((i + k) % 3))]), dot v x = 0 := by
    intro v hv
    by_cases hz : v.any (· != 0) = true
    · exact hnz v (List.mem_filter.2 ⟨hv, hz⟩)
    · apply dot_all_zero
      simpa [List.any_eq_true, List.all_eq_true] using hz
  have e0S : ∀ j, stOf RW RB RC 0 j = RW.S j := fun _ => rfl
  have e0L : ∀ j, lnOf RW RB RC 0 j = RW.L j := fun _ => rfl
  have hS : ∀ i : ℕ, i < 3 → (liftA2 RW).S i + stOf RW RB RC t k - (liftA2 RW).S 0 -
      stOf RW RB RC t ((i + k) % 3) - ((i + k) / 3 : ℕ) * p = 0 := by
    intro i hi
    have hz := hall _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩)
    rw [dot_sub, dot_sub, dot_sub, dot_addF, dot_SA, dot_SA,
      dot_vS ht3 (show k < dim 3 3 t by omega),
      dot_vS ht3 (show (i + k) % 3 < dim 3 3 t by rw [hdim]; exact Nat.mod_lt _ (by norm_num)),
      dot_smul, dot_vP, e0S, e0S, e0L, e0L] at hz
    rw [liftA2_S, liftA2_S]
    have e1 : ((2 - i : ℕ) : ℤ) = 2 - (i : ℤ) := by omega
    have e2 : ((2 - 0 : ℕ) : ℤ) = 2 - 0 := by norm_num
    rw [e1, e2] at hz
    linarith
  have hL : ∀ i : ℕ, i < 3 → (liftA2 RW).L i - lnOf RW RB RC t ((i + k) % 3) = 0 := by
    intro i hi
    have hz := hall _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
    rw [dot_sub, dot_LA,
      dot_vL ht3 (show (i + k) % 3 < dim 3 3 t by rw [hdim]; exact Nat.mod_lt _ (by norm_num)),
      e0L] at hz
    rw [liftA2_L]
    have e1 : ((2 - i : ℕ) : ℤ) = 2 - (i : ℤ) := by omega
    rw [e1] at hz
    linarith
  obtain ⟨-, -, -, -, cA, cB, cC⟩ := hadm
  have hE1 := hE 1 (by omega)
  have hE2 := hE 2 (by omega)
  rw [h1] at hE1; rw [h2] at hE2
  rcases htu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- `B` is a translate of `A`
    have htr : B = A.image (fun x => x + ((RB.S k - (liftA2 RW).S 0 : ℤ) : ZMod p)) :=
      translate_of_zero (liftA2 RW) RB hS hL
    have hBA : IsTranslate B A := ⟨_, htr⟩
    have hAB : IsTranslate A B := translate_symm htr
    have hcard := card_translate hBA
    have hδB : delta (trioR A B C) B A C = 1 := by
      unfold delta; rw [if_pos (Or.inl ⟨hr1, Or.inl hBA⟩)]
    refine ⟨⟨_, List.mem_cons_self, Sat.singleton (by rw [dot_sub, dot_one]; omega)⟩, ?_⟩
    by_cases e2 : (B.card : ℤ) - trioR A B C - 3 ≥ 2
    · exact ⟨_, List.mem_cons_self, Sat.singleton (by rw [dot_sub, dot_cst]; omega)⟩
    by_cases eC : (C.card : ℤ) - trioR A B C - 3 ≥ 1
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
        Sat.singleton (by rw [dot_sub, dot_one]; omega)⟩
    by_cases rr : trioR A B C ≤ 1
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        Sat.singleton (by rw [dot_sub, hr, dot_one]; omega)⟩
    exfalso
    have hδC : delta (trioR A B C) C A B = 1 := by
      unfold delta
      rw [if_pos (Or.inr ⟨by omega, hAB, by omega, by omega⟩)]
    omega
  · -- `C` is a translate of `A`
    have htr : C = A.image (fun x => x + ((RC.S k - (liftA2 RW).S 0 : ℤ) : ZMod p)) :=
      translate_of_zero (liftA2 RW) RC hS hL
    have hCA : IsTranslate C A := ⟨_, htr⟩
    have hAC : IsTranslate A C := translate_symm htr
    have hcard := card_translate hCA
    have hδC : delta (trioR A B C) C A B = 1 := by
      unfold delta; rw [if_pos (Or.inl ⟨hr1, Or.inl hCA⟩)]
    refine ⟨⟨_, List.mem_cons_self, Sat.singleton (by rw [dot_sub, dot_one]; omega)⟩, ?_⟩
    by_cases e2 : (C.card : ℤ) - trioR A B C - 3 ≥ 2
    · exact ⟨_, List.mem_cons_self, Sat.singleton (by rw [dot_sub, dot_cst]; omega)⟩
    by_cases eB : (B.card : ℤ) - trioR A B C - 3 ≥ 1
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
        Sat.singleton (by rw [dot_sub, dot_one]; omega)⟩
    by_cases rr : trioR A B C ≤ 1
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        Sat.singleton (by rw [dot_sub, hr, dot_one]; omega)⟩
    exfalso
    have hδB : delta (trioR A B C) B A C = 1 := by
      unfold delta
      rw [if_pos (Or.inr ⟨by omega, hAC, by omega, by omega⟩)]
    omega

/-- **(T)** at the model point of an admissible trio with run counts `(3, 3, 3)`. -/
theorem goodAT {A B C : Finset (ZMod p)} (hadm : Admissible A B C) (hr1 : 0 ≤ trioR A B C)
    (RW : RunLift (A.image (fun x => -x)) 3) (RB : RunLift B 3) (RC : RunLift C 3) (Q P : ℤ) :
    ∀ d ∈ disjAT, ∃ A' ∈ d, Sat A' (mpt 3 3 (stOf RW RB RC) (lnOf RW RB RC) p Q P) := by
  intro d hd
  unfold disjAT at hd
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hd
  obtain ⟨tu, htu, k, hk, hd⟩ := hd
  have := goodAT_one hadm hr1 RW RB RC Q P (t := tu.1) (u := tu.2) (k := k)
    (by rcases htu with rfl | rfl <;> simp) hk
  rcases hd with rfl | rfl
  · exact this.1
  · exact this.2

end BridgePlan.Triple3
