import P.Bridge.Finite2.Runs3.GoodB1
import P.Bridge.Finite2.Runs3.GoodMisc

/-!
# (B4): translates of `B` and `C` (Lemma `w9-align` and the corrections)

If `b = c` and all alignment quantities of alignment `k` vanish at the model point, then `C` is a translate
of `B` (`translate_of_diffs`), so the first correction gives `e_B ≥ 1` and the second excludes
`e_B = e_C = 1`, `e_A = 0`, `r ≥ 2`. Hence every disjunction of `disjB4` holds (`goodB4`).
-/

open Finset

set_option linter.deprecated false

namespace BridgePlan.Finite2

open LowDensity SysB Cert

variable {p : ℕ} [Fact p.Prime]

theorem dot_diff_S {A B C : Finset (ZMod p)} {b : ℕ} (RW : RunLift (A.image (fun x => -x)) 3)
    (RB : RunLift B b) (RC : RunLift C b) (Q P : ℤ) {i k : ℕ} (hi : i < b) (hk : k < b) :
    dot (sub (sub (sub (addF (vS b b 1 i) (vS b b 2 k)) (vS b b 1 0)) (vS b b 2 ((i + k) % b)))
        (smul (((i + k) / b : ℕ) : ℤ) (vP b b))) (mpt b b (stOf RW RB RC) (lnOf RW RB RC) p Q P) =
      RB.S i + RC.S k - RB.S 0 - RC.S ((i + k) % b : ℕ) - ((i + k) / b : ℕ) * p := by
  have hb : 0 < b := by omega
  rw [dot_sub, dot_sub, dot_sub, dot_addF, dot_vS (by omega) (show i < dim b b 1 from hi),
    dot_vS (by omega) (show k < dim b b 2 from hk), dot_vS (by omega) (show 0 < dim b b 1 from hb),
    dot_vS (by omega) (show (i + k) % b < dim b b 2 from Nat.mod_lt _ hb), dot_smul, dot_vP]
  simp only [stOf, Nat.cast_zero]

theorem dot_diff_L {A B C : Finset (ZMod p)} {b : ℕ} (RW : RunLift (A.image (fun x => -x)) 3)
    (RB : RunLift B b) (RC : RunLift C b) (Q P : ℤ) {i k : ℕ} (hi : i < b) (hk : k < b) :
    dot (sub (vL b b 1 i) (vL b b 2 ((i + k) % b))) (mpt b b (stOf RW RB RC) (lnOf RW RB RC) p Q P) =
      RB.L i - RC.L ((i + k) % b : ℕ) := by
  have hb : 0 < b := by omega
  rw [dot_sub, dot_vL (by omega) (show i < dim b b 1 from hi),
    dot_vL (by omega) (show (i + k) % b < dim b b 2 from Nat.mod_lt _ hb)]
  rfl

/-- Equal run data up to an index shift `k` and a translation make `C` a translate of `B`. -/
theorem translate_of_runs {B C : Finset (ZMod p)} {b : ℕ} (hb : 0 < b) (RB : RunLift B b)
    (RC : RunLift C b) (k : ℕ) (τ : ℤ)
    (hS : ∀ i : ℕ, i < b → RC.S (i + k) = RB.S i + τ) (hL : ∀ i : ℕ, i < b → RC.L (i + k) = RB.L i) :
    C = B.image (fun x => x + (τ : ZMod p)) := by
  have hS' : ∀ i : ℤ, RC.S (i + k) = RB.S i + τ ∧ RC.L (i + k) = RB.L i := by
    intro i
    obtain ⟨i₀, hi₀, q, rfl⟩ := reduce_idx hb i
    have h1 := RC.perS_mul (i₀ + k) q
    have h2 := RC.perL_mul (i₀ + k) q
    have h3 := RB.perS_mul i₀ q
    have h4 := RB.perL_mul i₀ q
    rw [show (i₀ : ℤ) + k + b * q = i₀ + b * q + k by ring] at h1 h2
    refine ⟨?_, ?_⟩
    · rw [h1, h3, hS i₀ hi₀]; ring
    · rw [h2, h4, hL i₀ hi₀]
  ext z
  obtain ⟨n, -, -, rfl⟩ := exists_rep (p := p) 0 z
  rw [RC.mem, mem_image]
  constructor
  · rintro ⟨i, h1, h2⟩
    obtain ⟨i₀, rfl⟩ : ∃ i₀ : ℤ, i = i₀ + k := ⟨i - k, by ring⟩
    obtain ⟨e1, e2⟩ := hS' i₀
    refine ⟨((n - τ : ℤ) : ZMod p), (RB.mem _).2 ⟨i₀, by omega, by omega⟩, by push_cast; ring⟩
  · rintro ⟨y, hy, e⟩
    obtain ⟨m, -, -, rfl⟩ := exists_rep (p := p) 0 y
    obtain ⟨i, h1, h2⟩ := (RB.mem m).1 hy
    obtain ⟨e1, e2⟩ := hS' i
    obtain ⟨q, hq⟩ := dvd_of_cast_eq (show ((n : ℤ) : ZMod p) = ((m + τ : ℤ) : ZMod p) by
      push_cast; rw [← e])
    refine ⟨i + k + b * q, ?_, ?_⟩
    · rw [RC.perS_mul, e1]; omega
    · rw [RC.perS_mul, RC.perL_mul, e1, e2]; omega

/-- **(B4)** at the model point of an admissible trio with `b = c`. -/
theorem goodB4 {A B C : Finset (ZMod p)} {b : ℕ} (hb : 0 < b) (hadm : Admissible A B C)
    (hr1 : 0 ≤ trioR A B C)
    (RW : RunLift (A.image (fun x => -x)) 3) (RB : RunLift B b) (RC : RunLift C b) (Q P : ℤ) :
    ∀ d ∈ disjB4 b b, ∃ A' ∈ d, Sat A' (mpt b b (stOf RW RB RC) (lnOf RW RB RC) p Q P) := by
  set x := mpt b b (stOf RW RB RC) (lnOf RW RB RC) p Q P
  obtain ⟨h0, h1, h2⟩ := lsum_lnOf RW RB RC hb hb
  have hWA : (A.image (fun x => -x)).card = A.card := card_image_of_injective _ neg_injective
  rw [hWA] at h0
  have hrv : rv b b (lnOf RW RB RC) p = trioR A B C := by unfold rv trioR; rw [h0, h1, h2]
  have hE : ∀ t, t < 3 → dot (eF b b t) x = lsum b b (lnOf RW RB RC) t - trioR A B C - 3 := by
    intro t ht; rw [dot_eF ht]; unfold ev; rw [hrv]
  have hr : dot (rF b b) x = trioR A B C := by rw [dot_rF, hrv]
  intro d hd
  unfold disjB4 at hd
  simp only [beq_self_eq_true, if_true, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hd
  obtain ⟨k, hk, hd⟩ := hd
  set ds := (diffsB b b k).flatMap fun v => [[sub (one b b) v], [addF (one b b) v]]
  -- a nonzero alignment quantity gives an alternative
  by_cases hnz : ∃ v ∈ diffsB b b k, dot v x ≠ 0
  · obtain ⟨v, hv, hvx⟩ := hnz
    have hmem : ∃ A' ∈ ds, Sat A' x := by
      rcases lt_or_gt_of_ne hvx with hlt | hgt
      · refine ⟨[addF (one b b) v], List.mem_flatMap.2 ⟨v, hv, by simp⟩, Sat.singleton ?_⟩
        rw [dot_addF, dot_one]; omega
      · refine ⟨[sub (one b b) v], List.mem_flatMap.2 ⟨v, hv, by simp⟩, Sat.singleton ?_⟩
        rw [dot_sub, dot_one]; omega
    obtain ⟨A', hA', hsat⟩ := hmem
    rcases hd with rfl | rfl
    · exact ⟨A', List.mem_cons_of_mem _ hA', hsat⟩
    · exact ⟨A', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hA')), hsat⟩
  push Not at hnz
  -- all alignment quantities vanish: `C` is a translate of `B`
  have hall : ∀ v ∈ ((List.range b).flatMap fun i =>
      [sub (sub (sub (addF (vS b b 1 i) (vS b b 2 k)) (vS b b 1 0)) (vS b b 2 ((i + k) % b)))
          (smul (((i + k) / b : ℕ) : ℤ) (vP b b)),
        sub (vL b b 1 i) (vL b b 2 ((i + k) % b))]), dot v x = 0 := by
    intro v hv
    by_cases hz : v.any (· != 0) = true
    · exact hnz v (List.mem_filter.2 ⟨hv, hz⟩)
    · apply dot_all_zero
      simpa [List.any_eq_true, List.all_eq_true] using hz
  have hS : ∀ i : ℕ, i < b → RC.S (i + k) = RB.S i + (RC.S k - RB.S 0) := by
    intro i hi
    have hz := hall _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩)
    rw [dot_diff_S RW RB RC Q P hi hk] at hz
    have hdec : ((i + k : ℕ) : ℤ) = ((i + k) % b : ℕ) + b * ((i + k) / b : ℕ) := by
      exact_mod_cast (Nat.mod_add_div (i + k) b).symm
    have := RC.perS_mul (((i + k) % b : ℕ) : ℤ) (((i + k) / b : ℕ) : ℤ)
    push_cast at hz hdec this ⊢
    rw [hdec, this]; linarith
  have hL : ∀ i : ℕ, i < b → RC.L (i + k) = RB.L i := by
    intro i hi
    have hz := hall _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
    rw [dot_diff_L RW RB RC Q P hi hk] at hz
    have hdec : ((i + k : ℕ) : ℤ) = ((i + k) % b : ℕ) + b * ((i + k) / b : ℕ) := by
      exact_mod_cast (Nat.mod_add_div (i + k) b).symm
    have := RC.perL_mul (((i + k) % b : ℕ) : ℤ) (((i + k) / b : ℕ) : ℤ)
    push_cast at hz hdec this ⊢
    rw [hdec, this]; linarith
  have htr := translate_of_runs hb RB RC k _ hS hL
  have hBC : IsTranslate B C := by
    refine ⟨-((RC.S k - RB.S 0 : ℤ) : ZMod p), ?_⟩
    have e : B = (B.image (fun x => x + ((RC.S k - RB.S 0 : ℤ) : ZMod p))).image
        (fun y => y + -((RC.S k - RB.S 0 : ℤ) : ZMod p)) := by
      rw [image_image]; ext z; simp
    rwa [← htr] at e
  have hcard : C.card = B.card := by
    rw [htr]; exact card_image_of_injective _ (add_left_injective _)
  obtain ⟨-, -, -, -, cA, cB, cC⟩ := hadm
  have hδB : delta (trioR A B C) B A C = 1 := by
    unfold delta; rw [if_pos (Or.inl ⟨hr1, Or.inr hBC⟩)]
  have hE1 := hE 1 (by omega)
  have hE0 := hE 0 (by omega)
  rw [h1] at hE1; rw [h0] at hE0
  rcases hd with rfl | rfl
  · exact ⟨_, List.mem_cons_self, Sat.singleton (by rw [dot_sub, dot_one]; omega)⟩
  · by_cases e2 : (B.card : ℤ) - trioR A B C - 3 ≥ 2
    · exact ⟨_, List.mem_cons_self, Sat.singleton (by rw [dot_sub, dot_cst]; omega)⟩
    by_cases eA : (A.card : ℤ) - trioR A B C - 3 ≥ 1
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
        Sat.singleton (by rw [dot_sub, dot_one]; omega)⟩
    by_cases rr : trioR A B C ≤ 1
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        Sat.singleton (by rw [dot_sub, hr, dot_one]; omega)⟩
    exfalso
    have hδA : delta (trioR A B C) A B C = 1 := by
      unfold delta
      rw [if_pos (Or.inr ⟨by omega, hBC, by omega, by rw [hcard]; omega⟩)]
    omega

end BridgePlan.Finite2
