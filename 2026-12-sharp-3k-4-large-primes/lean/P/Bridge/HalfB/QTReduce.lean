import P.Bridge.HalfB.MidFull
import P.Bridge.HalfB.Reduce2
import P.Bridge.HalfB.QoneG
import P.Bridge.HalfB.Half8

/-!
# Block `HalfB`: QUARTERTRANSFER reduced to Lemma w8b-outliers

w8b-s4.tex, "Existence of an exact cut". `OutliersStmt` is the sequence form of Lemma w8b-outliers
(along `Uf`: every point is a core point at most `(1/4 + 1/k)p` or a high point within `p/k` of `L`,
for every `k`). From it:
* `eventually_small`: `W`, `|2L − p|`, `|q|` are `o(p)` (from `HalfSetting`);
* `CutGood`, `mu`, `cutN`: the least scale `μ` at which the cut facts hold (with Lemma w8b-full, `mid_full`,
  for the middle), and `N = ⌊√(pμ)⌋ + 1`; `cleanCut_of_good`: a clean cut for `k` once `64k²μ ≤ p`;
* `cut_exists`: `∀ k, ∀ᶠ n, CleanCut k (N n)` (Lemma w8b-cutexists);
* the low-end inequality from `HighSparseStmt` (`noshort`, `tips_one`), and `quarterTransfer_of`;
* `no_halfTurn_reduced4`: `no_halfTurn` from the first half's `LimitFormsStmt`, `HighSparseStmt`, and
  `OutliersStmt`, `IntegerLemma`.
-/

open Finset Filter LowDensity
open scoped Pointwise

namespace BridgePlan.HalfB

open HalfAI

/-- **Lemma w8b-outliers**, sequence form. -/
def OutliersStmt : Prop :=
  ∀ (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)), QInput F c → ∀ k : ℕ, 1 ≤ k →
    ∀ᶠ n in Uf, ∀ i, ∀ x ∈ (c n).S i,
      4 * x ≤ F.p n + (F.p n : ℤ) / k ∨ (c n).L i - x ≤ (F.p n : ℤ) / k

/-- The primes tend to infinity along `Uf`. -/
theorem eventually_p_ge (F : FailSeq) (M : ℕ) : ∀ᶠ n in Uf, M ≤ F.p n := by
  have h : ∀ᶠ n in Uf, M ≤ n := (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite)
    (eventually_ge_atTop M)
  filter_upwards [h] with n hn
  exact le_trans hn (F.mono.id_le n)

/-- `W`, `|2L − p|` and `|q|` are `o(p)`. -/
theorem eventually_small (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hH : HalfSetting F c)
    (K : ℕ) (hK : 1 ≤ K) :
    ∀ᶠ n in Uf, (K : ℤ) * (c n).W ≤ F.p n ∧ (∀ i, (K : ℤ) * |2 * (c n).L i - F.p n| ≤ F.p n) ∧
      (K : ℤ) * |(c n).q| ≤ F.p n := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  set ε : ℝ := 1 / (16 * K) with hε
  have hε0 : 0 < ε := by positivity
  have hKε : (K : ℝ) * ε = 1 / 16 := by rw [hε]; field_simp
  filter_upwards [hH.diam ε hε0, hH.size ε hε0, hH.qsmall ε hε0, eventually_p_ge F (2 * K)]
    with n hd hs hq hp
  have hP0 : (0 : ℝ) ≤ (F.p n : ℝ) := by positivity
  have hpK : (2 * K : ℝ) ≤ (F.p n : ℝ) := by exact_mod_cast hp
  -- the errors `E_i`
  have hE : ∀ i, |((c n).E i : ℝ)| ≤ 5 * (ε * F.p n) := by
    intro i
    have e : ((c n).E i : ℝ) = (((c n).L i : ℝ) - F.p n / 2) - (((c n).sz i : ℝ) - F.p n / 4) +
        ((((c n).sz 0 : ℝ) - F.p n / 4) + (((c n).sz 1 : ℝ) - F.p n / 4) +
          (((c n).sz 2 : ℝ) - F.p n / 4)) := by
      simp only [LiftCfg.E, LiftCfg.r]; push_cast; ring
    rw [e]
    have h1 := abs_le.1 (hd i); have h2 := abs_le.1 (hs i); have h3 := abs_le.1 (hs 0)
    have h4 := abs_le.1 (hs 1); have h5 := abs_le.1 (hs 2)
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  refine ⟨?_, fun i => ?_, ?_⟩
  · have hW : ((c n).W : ℝ) ≤ 1 + ε * F.p n + 5 * (ε * F.p n) := by
      simp only [LiftCfg.W]; push_cast
      have hm : max |((c n).E 0 : ℝ)| (max |((c n).E 1 : ℝ)| |((c n).E 2 : ℝ)|) ≤
          5 * (ε * F.p n) := max_le (hE 0) (max_le (hE 1) (hE 2))
      linarith
    have key : (K : ℝ) * (c n).W ≤ F.p n := by
      have := mul_le_mul_of_nonneg_left hW hK0.le
      nlinarith
    have : (((K : ℤ) * (c n).W : ℤ) : ℝ) ≤ ((F.p n : ℤ) : ℝ) := by push_cast; exact key
    exact_mod_cast this
  · have h1 := hd i
    have key : (K : ℝ) * |2 * ((c n).L i : ℝ) - F.p n| ≤ F.p n := by
      have e : |2 * ((c n).L i : ℝ) - F.p n| = 2 * |((c n).L i : ℝ) - F.p n / 2| := by
        rw [show 2 * ((c n).L i : ℝ) - F.p n = 2 * (((c n).L i : ℝ) - F.p n / 2) by ring, abs_mul]
        norm_num
      rw [e]
      have := mul_le_mul_of_nonneg_left h1 hK0.le
      nlinarith
    have : (((K : ℤ) * |2 * (c n).L i - F.p n| : ℤ) : ℝ) ≤ ((F.p n : ℤ) : ℝ) := by
      push_cast; exact key
    exact_mod_cast this
  · have key : (K : ℝ) * |((c n).q : ℝ)| ≤ F.p n := by
      have := mul_le_mul_of_nonneg_left hq hK0.le
      nlinarith
    have : (((K : ℤ) * |(c n).q| : ℤ) : ℝ) ≤ ((F.p n : ℤ) : ℝ) := by push_cast; exact key
    exact_mod_cast this

/-- `W`, `|2L − p|`, `|q|` are at most `p / K`. -/
theorem eventually_small' (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n)) (hH : HalfSetting F c)
    (K : ℕ) (hK : 1 ≤ K) :
    ∀ᶠ n in Uf, (c n).W ≤ (F.p n : ℤ) / K ∧ (∀ i, |2 * (c n).L i - F.p n| ≤ (F.p n : ℤ) / K) ∧
      |(c n).q| ≤ (F.p n : ℤ) / K := by
  have hK0 : (0 : ℤ) < K := by exact_mod_cast hK
  filter_upwards [eventually_small F c hH K hK] with n ⟨h1, h2, h3⟩
  refine ⟨(Int.le_ediv_iff_mul_le hK0).2 (by linarith), fun i => (Int.le_ediv_iff_mul_le hK0).2
    (by linarith [h2 i]), (Int.le_ediv_iff_mul_le hK0).2 (by linarith)⟩

section Cut

variable {p : ℕ}

/-- The cut facts at the scale `m`. -/
def CutGood (c : LiftCfg p) (m : ℕ) : Prop :=
  c.W ≤ m ∧ (∀ i, |2 * c.L i - p| ≤ m) ∧ (∀ i, ∀ x ∈ c.S i, 4 * x ≤ p + m ∨ c.L i - x ≤ m) ∧
    (∀ i, ∀ s : ℤ, (m : ℤ) ≤ s → 4 * s + 4 * m ≤ p → s ∈ c.S i)

/-- The least such scale. -/
noncomputable def mu (c : LiftCfg p) : ℕ := sInf {m : ℕ | CutGood c m}

/-- The cut `N = ⌊√(pμ)⌋ + 1`. -/
noncomputable def cutN (c : LiftCfg p) : ℤ := ((Nat.sqrt (p * mu c) + 1 : ℕ) : ℤ)

/-- **A clean cut** for `k` once the cut facts hold at a scale `m` with `64 k² m ≤ p`. -/
theorem cleanCut_of_good {c : LiftCfg p} {m k : ℕ} (hk : 1 ≤ k) (hg : CutGood c m)
    (hm : 64 * (k * k) * m ≤ p) (hkp : 2 * k ≤ p) : CleanCut k c.toConfig (cutN c) := by
  have hmem : CutGood c (mu c) := Nat.sInf_mem (s := {m : ℕ | CutGood c m}) ⟨m, hg⟩
  have hle : mu c ≤ m := Nat.sInf_le hg
  set μ := mu c with hμ
  set s := Nat.sqrt (p * μ) with hs
  have h1 : 4 * k * μ ≤ s := by
    rw [hs, Nat.le_sqrt]
    have : 16 * (k * k) * μ ≤ p :=
      le_trans (Nat.mul_le_mul_left _ hle) (le_trans (Nat.mul_le_mul_right m (by omega)) hm)
    calc 4 * k * μ * (4 * k * μ) = (16 * (k * k) * μ) * μ := by ring
      _ ≤ p * μ := Nat.mul_le_mul_right _ this
  have h2 : 8 * k * s ≤ p := by
    have hs2 : s * s ≤ p * μ := Nat.sqrt_le (p * μ)
    have : 64 * (k * k) * μ ≤ p := le_trans (Nat.mul_le_mul_left _ hle) hm
    have h3 : (8 * k * s) * (8 * k * s) ≤ p * p := by
      calc (8 * k * s) * (8 * k * s) = 64 * (k * k) * (s * s) := by ring
        _ ≤ 64 * (k * k) * (p * μ) := Nat.mul_le_mul_left _ hs2
        _ = (64 * (k * k) * μ) * p := by ring
        _ ≤ p * p := Nat.mul_le_mul_right _ this
    exact Nat.mul_self_le_mul_self_iff.1 h3
  obtain ⟨gW, gL, gS, gF⟩ := hmem
  have hN : cutN c = (s : ℤ) + 1 := by simp only [cutN, hs, hμ]; push_cast; ring
  have h1' : 4 * (k : ℤ) * μ ≤ s := by exact_mod_cast h1
  have h2' : 8 * (k : ℤ) * s ≤ p := by exact_mod_cast h2
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hkp' : 2 * (k : ℤ) ≤ p := by exact_mod_cast hkp
  have hμ0 : (0 : ℤ) ≤ μ := by positivity
  have hkμ : (k : ℤ) * μ ≤ s := by nlinarith
  rw [hN]
  refine ⟨by positivity, by nlinarith, ?_, fun i => ?_, fun i x hx => ?_, fun i x hx1 hx2 => ?_⟩
  · rw [LiftCfg.W_toConfig]
    have := mul_le_mul_of_nonneg_left gW (by positivity : (0 : ℤ) ≤ k); linarith
  · have := mul_le_mul_of_nonneg_left (gL i) (by positivity : (0 : ℤ) ≤ k)
    simp only [LiftCfg.toConfig]; linarith
  · simp only [LiftCfg.toConfig] at hx ⊢
    rcases gS i x hx with h | h
    · left; have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℤ) ≤ k); nlinarith
    · right; have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℤ) ≤ k); nlinarith
  · simp only [LiftCfg.toConfig]
    apply gF i x
    · by_contra hlt; push_neg at hlt
      have : (k : ℤ) * x < k * μ := mul_lt_mul_of_pos_left hlt (by omega)
      linarith
    · have : (k : ℤ) * (4 * x + 4 * μ) ≤ k * p := by nlinarith
      exact le_of_mul_le_mul_left this (by omega)

end Cut

/-- The cut facts hold at the scale `p / K₁` along `Uf` (Lemmas w8b-outliers and w8b-full). -/
theorem good_eventually (hO : OutliersStmt) (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n))
    (hQ : QInput F c) (K1 : ℕ) (hK1 : 1 ≤ K1) : ∀ᶠ n in Uf, CutGood (c n) (F.p n / K1) := by
  filter_upwards [hO F c hQ (8 * K1) (by omega), eventually_small' F c hQ.1 (8 * K1) (by omega),
    hQ.1.lift, eventually_p_ge F (8 * K1)] with n ho hs hl hp
  letI := F.fact n
  obtain ⟨sW, sL, sq⟩ := hs
  set e : ℤ := (F.p n : ℤ) / ((8 * K1 : ℕ) : ℤ) with he
  have hK0 : (0 : ℤ) < ((8 * K1 : ℕ) : ℤ) := by exact_mod_cast (show 0 < 8 * K1 by omega)
  have hK1' : (0 : ℤ) < (K1 : ℤ) := by exact_mod_cast hK1
  have he1 : 1 ≤ e := (Int.le_ediv_iff_mul_le hK0).2 (by push_cast at hp ⊢; omega)
  have hm : (((F.p n / K1 : ℕ)) : ℤ) = (F.p n : ℤ) / K1 := by push_cast; rfl
  have h8 : 8 * e ≤ (((F.p n / K1 : ℕ)) : ℤ) := by
    rw [hm]
    apply (Int.le_ediv_iff_mul_le hK1').2
    have hee : e * ((8 * K1 : ℕ) : ℤ) ≤ (F.p n : ℤ) := by
      rw [he]; exact Int.ediv_mul_le (F.p n : ℤ) (ne_of_gt hK0)
    push_cast at hee
    linarith
  refine ⟨by linarith, fun i => by linarith [sL i], fun i x hx => ?_, fun i s h1 h2 => ?_⟩
  · rcases ho i x hx with h | h
    · left; push_cast at h; linarith
    · right; push_cast at h; linarith
  · have hout : ∀ i, ∀ x ∈ (c n).S i, 4 * x ≤ F.p n + 4 * e ∨ (c n).L i - e ≤ x := by
      intro i x hx
      rcases ho i x hx with h | h
      · left; push_cast at h; linarith
      · right; push_cast at h; linarith
    exact mid_full (e := e) (e' := e) (F.extremal n) (c n) hl (by omega) (by omega) hout
      (fun i => by linarith [sL i]) (by linarith) (by linarith) i

/-- **Lemma w8b-cutexists**: clean cuts for every error constant along `Uf`. -/
theorem cut_exists (hO : OutliersStmt) (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n))
    (hQ : QInput F c) : ∀ k : ℕ, ∀ᶠ n in Uf, CleanCut k (c n).toConfig (cutN (c n)) := by
  have main : ∀ k : ℕ, 1 ≤ k → ∀ᶠ n in Uf, CleanCut k (c n).toConfig (cutN (c n)) := by
    intro k hk
    filter_upwards [good_eventually hO F c hQ (64 * (k * k)) (by nlinarith),
      eventually_p_ge F (2 * k)] with n hg hp
    exact cleanCut_of_good hk hg (Nat.mul_div_le (F.p n) (64 * (k * k))) hp
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · filter_upwards [main 1 le_rfl] with n h
    exact CleanCut.mono (Nat.zero_le 1) h
  · exact main k hk

theorem D_toConfig {p : ℕ} (c : LiftCfg p) (i : Fin 3) : c.toConfig.D i = c.D i := by
  simp only [Config.D, LiftCfg.D, LiftCfg.P, LiftCfg.toConfig]
  fin_cases i <;> simp [j3, k3] <;> ring

/-- The low-end inequality (QUARTERTRANSFER l.104–110) from `HighSparseStmt`. -/
theorem lowEnd [PlanHyps] (hHS : HighSparseStmt) (F : FailSeq) (c : (n : ℕ) → LiftCfg (F.p n))
    (hQ : QInput F c) (N : ℕ → ℤ) (hcut : ∀ k : ℕ, ∀ᶠ n in Uf, CleanCut k (c n).toConfig (N n)) :
    ∀ᶠ n in Uf, ∃ i, (c n).q ≤ (c n).D i := by
  filter_upwards [eventually_noProg2 hHS F c hQ N hcut, hcut 16, hQ.1.lift, eventually_r_ge F 10,
    hQ.2.1] with n hnp hc hl hr hq0
  obtain ⟨hq0, -⟩ := hq0
  letI := F.fact n
  refine ⟨0, ?_⟩
  rw [← D_toConfig]
  rcases lt_or_gt_of_ne hq0 with h | h
  · have := D_nonneg (F.extremal n) (c n) hl 0; omega
  · have hall := noProg_of (F.extremal n) (by simp only [FailSeq.r] at hr; omega) (c n) hl le_rfl hc
      (by omega) hnp
    have := noshort (F.extremal n) (by simpa only [FailSeq.r] using hr) (c n) hl le_rfl hc (by omega)
      hall 0
    omega

/-- **QUARTERTRANSFER** from Lemma w8b-outliers (sequence form) and `HighSparseStmt`. -/
theorem quarterTransfer_of [PlanHyps] (hO : OutliersStmt) (hHS : HighSparseStmt) : QuarterTransferStmt :=
  fun F c hQ => ⟨fun n => cutN (c n), cut_exists hO F c hQ,
    lowEnd hHS F c hQ _ (cut_exists hO F c hQ)⟩

/-- **2.0** from the first half's `LimitFormsStmt` and `HighSparseStmt`, Lemma w8b-outliers in
sequence form, and the paper's Lemma integer (`IntegerLemma`); SEAM, QONE, TAILPRICE, CONTAINED,
HALFTURN and the cut construction are proved. -/
theorem no_halfTurn_reduced4 [PlanHyps] (hA : LimitFormsStmt) (hHS : HighSparseStmt) (hO : OutliersStmt)
    (hI : IntegerLemma) (F : FailSeq) : ¬ HalfTurn F :=
  no_halfTurn_reduced2 hA hHS (quarterTransfer_of hO hHS) seamFinite qoneFinite
    (qgeTwoFinite_of hI) F

end BridgePlan.HalfB
