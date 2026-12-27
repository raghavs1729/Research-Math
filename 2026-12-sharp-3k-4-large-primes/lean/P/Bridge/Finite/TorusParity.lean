import Mathlib.Tactic
import Mathlib.Data.Set.Card
import Mathlib.Data.Int.Interval
import Mathlib.Logic.Relation

/-!
# TORUS, part 1: crossing parity in `ℤ²` (w9-torus.tex, Lemmas `w9-disjoint`, `w9-cross`, `w9-line`)

Discrete replacement of the planar step. Points of `ℤ²` carry two colours `Wt` (white) and `Bk`
(black), related only by the condition `F` of Lemma `w9-F`: a white point minus a black point is
never in `P = [0, u−1] × {0} ∪ [0, v−1] × {1}`. Steps are `Δ = (P − P) ∖ 0` (`Dstep`, for `v ≤ u`),
so every edge stays on a row (horizontal) or joins two adjacent rows (rising).

For a periodic white path `Q` (`Q (i + n) = Q i + μ`) with `μ₂ ≠ 0`, `clo Q (X, k)` counts the white
edges between the rows `k`, `k + 1` whose lower end lies strictly to the right of `X`. Its parity
* is constant along black edges (`clo_step`: the cases of Lemma `w9-disjoint`, all from `F`, and a
  row count `row_parity` for passing through a row),
* is invariant under translation by `μ` (`clo_add_mu`),
* is `0` far right and `|{edges between the rows}| ≡ 1` far left (`clo_far`, `N_odd`).
A black closed walk with displacement `λ`, `det(λ, μ) ≠ 0`, then reaches points far left and far right
of one row modulo `μ` (`parity_false`). `line` is Lemma `w9-line`: `det(λ, μ) = 0` for a black
closed walk `λ` and a white closed walk `μ` (if `μ₂ = 0` the colours are exchanged by `z ↦ −z`).
-/

open Finset Relation

namespace BridgePlan.Finite.Torus

/-- The two rows `P = [0, u−1] × {0} ∪ [0, v−1] × {1}`. -/
def Pset (u v : ℤ) (z : ℤ × ℤ) : Prop :=
  (z.2 = 0 ∧ 0 ≤ z.1 ∧ z.1 ≤ u - 1) ∨ (z.2 = 1 ∧ 0 ≤ z.1 ∧ z.1 ≤ v - 1)

/-- The steps `Δ = (P − P) ∖ 0` (for `v ≤ u`). -/
def Dstep (u v : ℤ) (d : ℤ × ℤ) : Prop :=
  (d.2 = 0 ∧ d.1 ≠ 0 ∧ -(u - 1) ≤ d.1 ∧ d.1 ≤ u - 1) ∨
    (d.2 = 1 ∧ -(u - 1) ≤ d.1 ∧ d.1 ≤ v - 1) ∨ (d.2 = -1 ∧ -(v - 1) ≤ d.1 ∧ d.1 ≤ u - 1)

/-- An edge of colour `K`. -/
def Step (u v : ℤ) (K : ℤ × ℤ → Prop) (z z' : ℤ × ℤ) : Prop := K z ∧ K z' ∧ Dstep u v (z' - z)

theorem dstep_neg {u v : ℤ} {d : ℤ × ℤ} : Dstep u v (-d) ↔ Dstep u v d := by
  simp only [Dstep, Prod.fst_neg, Prod.snd_neg]; omega

theorem step_symm {u v : ℤ} {K : ℤ × ℤ → Prop} {z z' : ℤ × ℤ} (h : Step u v K z z') :
    Step u v K z' z := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h2, h1, ?_⟩
  rw [← dstep_neg, neg_sub]; exact h3

theorem rtg_symm {u v : ℤ} {K : ℤ × ℤ → Prop} {a b : ℤ × ℤ} (h : ReflTransGen (Step u v K) a b) :
    ReflTransGen (Step u v K) b a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.head (step_symm hbc) ih

theorem ncard_shift (P : ℤ → Prop) (c : ℤ) : {i : ℤ | P (i + c)}.ncard = {i : ℤ | P i}.ncard := by
  have : {i : ℤ | P (i + c)} = (fun i => i - c) '' {i | P i} := by
    ext j; simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro h; exact ⟨j + c, h, by ring⟩
    · rintro ⟨i, hi, rfl⟩; simpa using hi
  rw [this, Set.ncard_image_of_injective _ sub_left_injective]

/-- A periodic path of colour `Wt`. -/
structure WPath (u v : ℤ) (Wt : ℤ × ℤ → Prop) where
  Q : ℤ → ℤ × ℤ
  n : ℕ
  μ : ℤ × ℤ
  hn : 0 < n
  per : ∀ i, Q (i + n) = Q i + μ
  wt : ∀ i, Wt (Q i)
  st : ∀ i, Dstep u v (Q (i + 1) - Q i)

/-- Condition `F` (Lemma `w9-F`) for two points given by coordinates. -/
theorem F_pair {u v : ℤ} {Wt Bk : ℤ × ℤ → Prop} (F : ∀ z z', Wt z → Bk z' → ¬ Pset u v (z - z'))
    {a k b l : ℤ} (h1 : Wt (a, k)) (h2 : Bk (b, l)) :
    ¬ ((k - l = 0 ∧ 0 ≤ a - b ∧ a - b ≤ u - 1) ∨ (k - l = 1 ∧ 0 ≤ a - b ∧ a - b ≤ v - 1)) := by
  have := F _ _ h1 h2
  unfold Pset at this
  simpa only [Prod.mk_sub_mk] using this

namespace WPath

variable {u v : ℤ} {Wt : ℤ × ℤ → Prop} (K : WPath u v Wt)

def y (i : ℤ) : ℤ := (K.Q i).2
def x (i : ℤ) : ℤ := (K.Q i).1

theorem st' (i : ℤ) :
    (K.y (i + 1) - K.y i = 0 ∧ K.x (i + 1) - K.x i ≠ 0 ∧ -(u - 1) ≤ K.x (i + 1) - K.x i ∧
        K.x (i + 1) - K.x i ≤ u - 1) ∨
      (K.y (i + 1) - K.y i = 1 ∧ -(u - 1) ≤ K.x (i + 1) - K.x i ∧ K.x (i + 1) - K.x i ≤ v - 1) ∨
      (K.y (i + 1) - K.y i = -1 ∧ -(v - 1) ≤ K.x (i + 1) - K.x i ∧ K.x (i + 1) - K.x i ≤ u - 1) := by
  have := K.st i
  simp only [Dstep, Prod.fst_sub, Prod.snd_sub] at this
  exact this

theorem dy (i : ℤ) : K.y (i + 1) = K.y i ∨ K.y (i + 1) = K.y i + 1 ∨ K.y (i + 1) = K.y i - 1 := by
  have := K.st' i; omega

theorem wt_xy (i : ℤ) : Wt (K.x i, K.y i) := K.wt i

theorem per_mul (i q : ℤ) : K.Q (i + q * K.n) = K.Q i + q • K.μ := by
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih =>
    rw [show i + ((q : ℤ) + 1) * K.n = (i + q * K.n) + K.n by ring, K.per, ih, add_smul, one_smul,
      add_assoc]
  | pred q ih =>
    have h := K.per (i + (-(q : ℤ) - 1) * K.n)
    rw [show i + (-(q : ℤ) - 1) * K.n + K.n = i + -(q : ℤ) * K.n by ring, ih] at h
    have e : K.Q i + (-(q : ℤ) - 1) • K.μ = K.Q i + -(q : ℤ) • K.μ - K.μ := by
      rw [sub_smul, one_smul]; abel
    rw [e, h]; abel

theorem y_add_mul (i q : ℤ) : K.y (i + q * K.n) = K.y i + q * K.μ.2 := by
  unfold y; rw [per_mul]; simp

theorem x_add_mul (i q : ℤ) : K.x (i + q * K.n) = K.x i + q * K.μ.1 := by
  unfold x; rw [per_mul]; simp

theorem y_add_n (i : ℤ) : K.y (i + K.n) = K.y i + K.μ.2 := by
  unfold y; rw [K.per]; simp

theorem x_add_n (i : ℤ) : K.x (i + K.n) = K.x i + K.μ.1 := by
  unfold x; rw [K.per]; simp

/-- A bound for the deviation from the periodic drift. -/
def M : ℤ := ∑ r ∈ range K.n, (|K.y r| + |K.x r|)

theorem M_nonneg : 0 ≤ K.M := sum_nonneg (fun _ _ => by positivity)

theorem bound (i : ℤ) : |K.y i - (i / K.n) * K.μ.2| ≤ K.M ∧ |K.x i - (i / K.n) * K.μ.1| ≤ K.M := by
  have hn : (0 : ℤ) < K.n := by exact_mod_cast K.hn
  have h1 : i = i % K.n + (i / K.n) * K.n := by rw [mul_comm]; exact (Int.emod_add_mul_ediv i K.n).symm
  have h0 : 0 ≤ i % K.n := Int.emod_nonneg _ hn.ne'
  have hlt : i % K.n < K.n := Int.emod_lt_of_pos _ hn
  have hr' : (((i % K.n).toNat : ℕ) : ℤ) = i % K.n := Int.toNat_of_nonneg h0
  have hrn : (i % K.n).toNat < K.n := by omega
  have hy : K.y i = K.y (i % K.n) + (i / K.n) * K.μ.2 := by
    conv_lhs => rw [h1]
    rw [y_add_mul]
  have hx : K.x i = K.x (i % K.n) + (i / K.n) * K.μ.1 := by
    conv_lhs => rw [h1]
    rw [x_add_mul]
  have hle : |K.y (i % K.n)| + |K.x (i % K.n)| ≤ K.M := by
    rw [← hr']
    exact single_le_sum (f := fun r : ℕ => |K.y r| + |K.x r|) (fun _ _ => by positivity)
      (mem_range.2 hrn)
  constructor
  · rw [hy, add_sub_cancel_right]; linarith [abs_nonneg (K.x (i % K.n))]
  · rw [hx, add_sub_cancel_right]; linarith [abs_nonneg (K.y (i % K.n))]

theorem abs_y0 : |K.y 0| ≤ K.M := by
  have := K.bound 0
  simpa using this.1

theorem fin_rows (hμ : K.μ.2 ≠ 0) (a b : ℤ) :
    ∃ B : ℤ, ∀ i, a ≤ K.y i → K.y i ≤ b → -B ≤ i ∧ i ≤ B := by
  refine ⟨K.n * (|a| + |b| + K.M + 1), fun i ha hb => ?_⟩
  obtain ⟨hy, -⟩ := K.bound i
  have hn : (0 : ℤ) < K.n := by exact_mod_cast K.hn
  have h1 : i = i % K.n + K.n * (i / K.n) := (Int.emod_add_mul_ediv i K.n).symm
  have h0 : 0 ≤ i % K.n := Int.emod_nonneg _ hn.ne'
  have hlt : i % K.n < K.n := Int.emod_lt_of_pos _ hn
  set q := i / K.n
  have hyab : |K.y i| ≤ |a| + |b| := abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg b],
    by linarith [le_abs_self b, abs_nonneg a]⟩
  have hqm : |q * K.μ.2| ≤ |a| + |b| + K.M := by
    have := abs_sub_abs_le_abs_sub (q * K.μ.2) (K.y i)
    rw [abs_sub_comm] at this
    linarith
  have hq : |q| ≤ |a| + |b| + K.M := by
    have : |q| ≤ |q * K.μ.2| := by
      rw [abs_mul]; exact le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs hμ)
    linarith
  have e1 : K.n * q ≤ K.n * |q| := mul_le_mul_of_nonneg_left (le_abs_self q) hn.le
  have e2 : -(K.n * |q|) ≤ K.n * q := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le q) hn.le; linarith
  have e3 : K.n * |q| ≤ K.n * (|a| + |b| + K.M) := mul_le_mul_of_nonneg_left hq hn.le
  constructor <;> nlinarith

theorem finite_rows (hμ : K.μ.2 ≠ 0) (a b : ℤ) : {i : ℤ | a ≤ K.y i ∧ K.y i ≤ b}.Finite := by
  obtain ⟨B, hB⟩ := K.fin_rows hμ a b
  exact (Set.finite_Icc (-B) B).subset (fun i hi => Set.mem_Icc.2 (hB i hi.1 hi.2))

/-- Edge `i` joins the rows `k` and `k + 1`. -/
def S (k i : ℤ) : Prop := (K.y i = k ∧ K.y (i + 1) = k + 1) ∨ (K.y i = k + 1 ∧ K.y (i + 1) = k)

/-- Abscissa of the lower end of edge `i`. -/
def lowX (i : ℤ) : ℤ := if K.y i < K.y (i + 1) then K.x i else K.x (i + 1)

/-- Abscissa of the upper end of edge `i`. -/
def upX (i : ℤ) : ℤ := if K.y i < K.y (i + 1) then K.x (i + 1) else K.x i

/-- White edges between rows `k`, `k + 1` with lower end right of `X`, for `z = (X, k)`. -/
noncomputable def clo (z : ℤ × ℤ) : ℕ := {i : ℤ | K.S z.2 i ∧ z.1 < K.lowX i}.ncard

/-- White edges between rows `k − 1`, `k` with upper end right of `X`, for `z = (X, k)`. -/
noncomputable def chi (z : ℤ × ℤ) : ℕ := {i : ℤ | K.S (z.2 - 1) i ∧ z.1 < K.upX i}.ncard

/-- The ends of an edge between rows `k`, `k + 1`. -/
theorem strip_data {k i : ℤ} (h : K.S k i) :
    Wt (K.lowX i, k) ∧ Wt (K.upX i, k + 1) ∧ -(u - 1) ≤ K.upX i - K.lowX i ∧
      K.upX i - K.lowX i ≤ v - 1 := by
  have st := K.st' i
  have w0 := K.wt_xy i
  have w1 := K.wt_xy (i + 1)
  unfold S at h; unfold lowX upX
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hc : K.y i < K.y (i + 1) := by omega
    rw [if_pos hc, if_pos hc]
    rw [h1] at w0; rw [h2] at w1
    exact ⟨w0, w1, by omega, by omega⟩
  · have hc : ¬ K.y i < K.y (i + 1) := by omega
    rw [if_neg hc, if_neg hc]
    rw [h1] at w0; rw [h2] at w1
    exact ⟨w1, w0, by omega, by omega⟩

/-- Passing through a row: `clo + chi` is even where no white horizontal edge straddles `X`. -/
theorem row_parity (hμ : K.μ.2 ≠ 0) (X k : ℤ)
    (hns : ∀ i, K.y i = k → K.y (i + 1) = k → (X < K.x i ↔ X < K.x (i + 1))) :
    (K.clo (X, k) + K.chi (X, k)) % 2 = 0 := by
  have hfin := K.finite_rows hμ (k - 1) (k + 1)
  have dy := K.dy
  unfold clo chi
  simp only
  have fA1 : {i : ℤ | K.S k i ∧ X < K.lowX i}.Finite := hfin.subset (by
    intro i hi; simp only [S, Set.mem_ofPred_eq] at hi ⊢; omega)
  have fA2 : {i : ℤ | K.S (k - 1) i ∧ X < K.upX i}.Finite := hfin.subset (by
    intro i hi; simp only [S, Set.mem_ofPred_eq] at hi ⊢; omega)
  have fR : {i : ℤ | K.y i = k ∧ X < K.x i}.Finite := hfin.subset (by
    intro i hi; simp only [Set.mem_ofPred_eq] at hi ⊢; omega)
  have fE2 : {i : ℤ | K.y (i + 1) = k ∧ X < K.x (i + 1) ∧ K.y i ≠ k}.Finite := hfin.subset (by
    intro i hi; simp only [Set.mem_ofPred_eq] at hi ⊢; have := dy i; omega)
  have hU : {i : ℤ | K.S k i ∧ X < K.lowX i} ∪ {i : ℤ | K.S (k - 1) i ∧ X < K.upX i} =
      {i : ℤ | K.y i = k ∧ X < K.x i ∧ K.y (i + 1) ≠ k} ∪
        {i : ℤ | K.y (i + 1) = k ∧ X < K.x (i + 1) ∧ K.y i ≠ k} := by
    ext i
    simp only [Set.mem_union, Set.mem_ofPred_eq, S, lowX, upX]
    rcases dy i with h | h | h <;> split_ifs <;> omega
  have hd1 : Disjoint {i : ℤ | K.S k i ∧ X < K.lowX i} {i : ℤ | K.S (k - 1) i ∧ X < K.upX i} :=
    Set.disjoint_left.2 (fun i h1 h2 => by simp only [Set.mem_ofPred_eq, S] at h1 h2; omega)
  have hd2 : Disjoint {i : ℤ | K.y i = k ∧ X < K.x i ∧ K.y (i + 1) ≠ k}
      {i : ℤ | K.y (i + 1) = k ∧ X < K.x (i + 1) ∧ K.y i ≠ k} :=
    Set.disjoint_left.2 (fun i h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega)
  have fE1 : {i : ℤ | K.y i = k ∧ X < K.x i ∧ K.y (i + 1) ≠ k}.Finite :=
    fR.subset (fun i hi => ⟨hi.1, hi.2.1⟩)
  have c1 := Set.ncard_union_eq hd1 fA1 fA2
  have c2 := Set.ncard_union_eq hd2 fE1 fE2
  rw [hU] at c1
  -- `E1 = R ∖ H`
  have hH : {i : ℤ | K.y i = k ∧ K.y (i + 1) = k ∧ X < K.x i} ⊆ {i : ℤ | K.y i = k ∧ X < K.x i} :=
    fun i hi => ⟨hi.1, hi.2.2⟩
  have c3 := Set.ncard_sdiff_add_ncard_of_subset hH fR
  have e3 : {i : ℤ | K.y i = k ∧ X < K.x i} \ {i : ℤ | K.y i = k ∧ K.y (i + 1) = k ∧ X < K.x i} =
      {i : ℤ | K.y i = k ∧ X < K.x i ∧ K.y (i + 1) ≠ k} := by
    ext i; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]; omega
  rw [e3] at c3
  -- `E2` shifted is `R ∖ H'`
  have c4 : {i : ℤ | K.y (i + 1) = k ∧ X < K.x (i + 1) ∧ K.y i ≠ k}.ncard =
      {j : ℤ | K.y j = k ∧ X < K.x j ∧ K.y (j - 1) ≠ k}.ncard := by
    rw [← ncard_shift (fun j => K.y j = k ∧ X < K.x j ∧ K.y (j - 1) ≠ k) 1]
    simp only [add_sub_cancel_right]
  have hH' : {j : ℤ | K.y j = k ∧ K.y (j - 1) = k ∧ X < K.x j} ⊆ {i : ℤ | K.y i = k ∧ X < K.x i} :=
    fun i hi => ⟨hi.1, hi.2.2⟩
  have c5 := Set.ncard_sdiff_add_ncard_of_subset hH' fR
  have e5 : {i : ℤ | K.y i = k ∧ X < K.x i} \ {j : ℤ | K.y j = k ∧ K.y (j - 1) = k ∧ X < K.x j} =
      {j : ℤ | K.y j = k ∧ X < K.x j ∧ K.y (j - 1) ≠ k} := by
    ext i; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]; omega
  rw [e5] at c5
  have c6 : {j : ℤ | K.y j = k ∧ K.y (j - 1) = k ∧ X < K.x j}.ncard =
      {i : ℤ | K.y i = k ∧ K.y (i + 1) = k ∧ X < K.x i}.ncard := by
    rw [← ncard_shift (fun j => K.y j = k ∧ K.y (j - 1) = k ∧ X < K.x j) 1]
    congr 1
    ext i
    simp only [add_sub_cancel_right, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, (hns i h2 h1).2 h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, (hns i h1 h2).1 h3⟩
  omega

theorem hns_of {Bk : ℤ × ℤ → Prop} (F : ∀ z z', Wt z → Bk z' → ¬ Pset u v (z - z'))
    {X k : ℤ} (hz : Bk (X, k)) :
    ∀ i, K.y i = k → K.y (i + 1) = k → (X < K.x i ↔ X < K.x (i + 1)) := by
  intro i h1 h2
  have w0 := K.wt_xy i
  have w1 := K.wt_xy (i + 1)
  rw [h1] at w0; rw [h2] at w1
  have f0 := F_pair F w0 hz
  have f1 := F_pair F w1 hz
  have st := K.st' i
  omega

theorem clo_horiz {Bk : ℤ × ℤ → Prop} (F : ∀ z z', Wt z → Bk z' → ¬ Pset u v (z - z'))
    {b k s : ℤ} (hz : Bk (b, k)) (hz' : Bk (b + s, k)) (hs : s ≠ 0) (hs1 : -(u - 1) ≤ s)
    (hs2 : s ≤ u - 1) : K.clo (b, k) = K.clo (b + s, k) := by
  unfold clo
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hS, hl⟩
    refine ⟨hS, ?_⟩
    have w := (K.strip_data hS).1
    have f0 := F_pair F w hz
    have f1 := F_pair F w hz'
    omega
  · rintro ⟨hS, hl⟩
    refine ⟨hS, ?_⟩
    have w := (K.strip_data hS).1
    have f0 := F_pair F w hz
    have f1 := F_pair F w hz'
    omega

theorem clo_rise {Bk : ℤ × ℤ → Prop} (F : ∀ z z', Wt z → Bk z' → ¬ Pset u v (z - z'))
    {b b' k : ℤ} (hz : Bk (b, k)) (hz' : Bk (b', k + 1)) (h1 : -(u - 1) ≤ b' - b)
    (h2 : b' - b ≤ v - 1) : K.clo (b, k) = K.chi (b', k + 1) := by
  unfold clo chi
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, add_sub_cancel_right]
  constructor
  · rintro ⟨hS, hl⟩
    refine ⟨hS, ?_⟩
    obtain ⟨wl, wu, d1, d2⟩ := K.strip_data hS
    have f1 := F_pair F wl hz
    have f2 := F_pair F wu hz'
    have f3 := F_pair F wu hz
    omega
  · rintro ⟨hS, hl⟩
    refine ⟨hS, ?_⟩
    obtain ⟨wl, wu, d1, d2⟩ := K.strip_data hS
    have f1 := F_pair F wl hz
    have f2 := F_pair F wu hz'
    have f3 := F_pair F wu hz
    omega

/-- The parity of `clo` is constant along black edges. -/
theorem clo_step {Bk : ℤ × ℤ → Prop} (F : ∀ z z', Wt z → Bk z' → ¬ Pset u v (z - z'))
    (hμ : K.μ.2 ≠ 0) {z z' : ℤ × ℤ} (h : Step u v Bk z z') : K.clo z % 2 = K.clo z' % 2 := by
  obtain ⟨hz, hz', hd⟩ := h
  obtain ⟨b, k⟩ := z
  obtain ⟨b', k'⟩ := z'
  simp only [Dstep, Prod.mk_sub_mk] at hd
  rcases hd with ⟨e, hne, h1, h2⟩ | ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
  · have hk : k' = k := by omega
    subst hk
    have e1 : b + (b' - b) = b' := by ring
    have := K.clo_horiz F hz (s := b' - b) (by rw [e1]; exact hz') hne h1 h2
    rw [this, e1]
  · have hk : k' = k + 1 := by omega
    subst hk
    have e1 := K.clo_rise F hz hz' h1 h2
    have e2 := K.row_parity hμ b' (k + 1) (K.hns_of F hz')
    omega
  · have hk : k = k' + 1 := by omega
    subst hk
    have e1 := K.clo_rise F hz' hz (by omega) (by omega)
    have e2 := K.row_parity hμ b (k' + 1) (K.hns_of F hz)
    omega

theorem clo_add_mu (z : ℤ × ℤ) : K.clo (z + K.μ) = K.clo z := by
  unfold clo
  rw [← ncard_shift _ (K.n : ℤ)]
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, S, lowX]
  rw [show i + K.n + 1 = i + 1 + K.n by ring, K.y_add_n, K.y_add_n, K.x_add_n, K.x_add_n]
  split_ifs <;> omega

theorem clo_add_smul (z : ℤ × ℤ) (s : ℤ) : K.clo (z + s • K.μ) = K.clo z := by
  induction s using Int.induction_on with
  | zero => simp
  | succ s ih => rw [add_smul, one_smul, ← add_assoc, clo_add_mu, ih]
  | pred s ih =>
    rw [← ih, show z + -(s : ℤ) • K.μ = (z + (-(s : ℤ) - 1) • K.μ) + K.μ by
      rw [sub_smul, one_smul]; abel, clo_add_mu]

/-- Changes of a Boolean sequence. -/
theorem bool_changes (f : ℤ → Bool) (a : ℤ) : ∀ m : ℕ,
    (((Ico a (a + m)).filter (fun i => f i ≠ f (i + 1))).card % 2 = 1 ↔ f a ≠ f (a + m))
  | 0 => by simp
  | m + 1 => by
    have ih := bool_changes f a m
    have e : Ico a (a + ((m + 1 : ℕ) : ℤ)) = insert (a + m) (Ico a (a + m)) := by
      ext i; simp only [mem_Ico, mem_insert]; push_cast; omega
    have e2 : a + ((m + 1 : ℕ) : ℤ) = a + m + 1 := by push_cast; ring
    rw [e, filter_insert, e2]
    have hn : (a + m) ∉ (Ico a (a + m)).filter (fun i => f i ≠ f (i + 1)) := by simp
    by_cases hc : f (a + ↑m) ≠ f (a + ↑m + 1)
    · rw [if_pos hc, card_insert_of_notMem hn]
      revert ih hc
      cases f a <;> cases f (a + ↑m) <;> cases f (a + ↑m + 1) <;> simp <;> omega
    · rw [if_neg hc]
      revert ih hc
      cases f a <;> cases f (a + ↑m) <;> cases f (a + ↑m + 1) <;> simp

/-- The number of white edges between two adjacent rows is odd. -/
theorem N_odd (hμ : K.μ.2 ≠ 0) (k : ℤ) : {i : ℤ | K.S k i}.ncard % 2 = 1 := by
  classical
  have hn : (0 : ℤ) < K.n := by exact_mod_cast K.hn
  have hM0 := K.abs_y0
  have hM := K.M_nonneg
  set J : ℤ := |k| + K.M + 2 with hJ
  have hJ0 : 0 ≤ J := by have := abs_nonneg k; linarith
  have cov : ∀ i, K.S k i → -(K.n * J) ≤ i ∧ i < K.n * J := by
    intro i hi
    obtain ⟨hy, -⟩ := K.bound i
    have h1 : i = i % K.n + K.n * (i / K.n) := (Int.emod_add_mul_ediv i K.n).symm
    have h0 : 0 ≤ i % K.n := Int.emod_nonneg _ hn.ne'
    have hlt : i % K.n < K.n := Int.emod_lt_of_pos _ hn
    set q := i / K.n
    have hyk : |K.y i| ≤ |k| + 1 := by
      unfold S at hi
      rcases hi with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · linarith [abs_nonneg k]
      · exact (abs_add_le k 1).trans (by simp)
    have hqm : |q * K.μ.2| ≤ |k| + 1 + K.M := by
      have := abs_sub_abs_le_abs_sub (q * K.μ.2) (K.y i)
      rw [abs_sub_comm] at this
      linarith
    have hq : |q| ≤ |k| + 1 + K.M := by
      have : |q| ≤ |q * K.μ.2| := by
        rw [abs_mul]; exact le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs hμ)
      linarith
    have hq1 := abs_le.1 hq
    have e1 : K.n * q ≤ K.n * (|k| + 1 + K.M) := mul_le_mul_of_nonneg_left hq1.2 hn.le
    have e2 : K.n * (-(|k| + 1 + K.M)) ≤ K.n * q := mul_le_mul_of_nonneg_left hq1.1 hn.le
    constructor <;> nlinarith
  have yJ : K.y (K.n * J) = K.y 0 + J * K.μ.2 := by
    have := K.y_add_mul 0 J; rwa [zero_add, mul_comm J] at this
  have ymJ : K.y (-(K.n * J)) = K.y 0 + (-J) * K.μ.2 := by
    have := K.y_add_mul 0 (-J); rw [zero_add] at this
    rw [show -(↑K.n * J) = -J * ↑K.n by ring]; exact this
  have hm0 : (0 : ℤ) ≤ 2 * K.n * J := by positivity
  set m : ℕ := (2 * K.n * J).toNat with hm
  have hmz : (m : ℤ) = 2 * K.n * J := Int.toNat_of_nonneg hm0
  have hend : -(K.n * J) + (m : ℤ) = K.n * J := by rw [hmz]; ring
  have hdiff : decide (K.y (-(K.n * J)) ≤ k) ≠ decide (K.y (-(K.n * J) + m) ≤ k) := by
    rw [hend, yJ, ymJ]
    have hk := le_abs_self k
    have hk' := neg_abs_le k
    have hy0 := abs_le.1 hM0
    rcases lt_or_gt_of_ne hμ with h | h
    · have e1 : J * K.μ.2 ≤ -J := by nlinarith
      have e2 : J ≤ (-J) * K.μ.2 := by nlinarith
      simp only [ne_eq, decide_eq_decide]
      intro hiff; have := hiff.2 (by linarith); linarith
    · have e1 : J ≤ J * K.μ.2 := by nlinarith
      have e2 : (-J) * K.μ.2 ≤ -J := by nlinarith
      simp only [ne_eq, decide_eq_decide]
      intro hiff; have := hiff.1 (by linarith); linarith
  have hset : {i : ℤ | K.S k i} =
      ↑((Ico (-(K.n * J)) (-(K.n * J) + m)).filter (fun i => K.S k i)) := by
    ext i
    simp only [Set.mem_ofPred_eq, coe_filter, mem_Ico]
    constructor
    · intro h; have := cov i h; exact ⟨⟨this.1, by omega⟩, h⟩
    · exact fun h => h.2
  rw [hset, Set.ncard_coe_finset]
  have hf : (Ico (-(K.n * J)) (-(K.n * J) + m)).filter (fun i => K.S k i) =
      (Ico (-(K.n * J)) (-(K.n * J) + m)).filter
        (fun i => decide (K.y i ≤ k) ≠ decide (K.y (i + 1) ≤ k)) := by
    apply filter_congr
    intro i _
    simp only [ne_eq, decide_eq_decide, S]
    have := K.dy i
    omega
  rw [hf]
  exact (bool_changes _ _ _).2 hdiff

theorem clo_far (hμ : K.μ.2 ≠ 0) (k : ℤ) : ∃ G : ℤ, ∀ X : ℤ,
    (G ≤ X → K.clo (X, k) = 0) ∧ (X < -G → K.clo (X, k) = {i : ℤ | K.S k i}.ncard) := by
  have hT : {i : ℤ | K.S k i}.Finite :=
    (K.finite_rows hμ k (k + 1)).subset (fun i hi => by
      simp only [S, Set.mem_ofPred_eq] at hi ⊢; omega)
  obtain ⟨G1, hG1⟩ := (hT.image K.lowX).bddAbove
  obtain ⟨G2, hG2⟩ := (hT.image K.lowX).bddBelow
  refine ⟨|G1| + |G2|, fun X => ⟨fun hX => ?_, fun hX => ?_⟩⟩
  · unfold clo
    simp only
    have : {i : ℤ | K.S k i ∧ X < K.lowX i} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro i ⟨hS, hl⟩
      have := hG1 ⟨i, hS, rfl⟩
      linarith [le_abs_self G1, abs_nonneg G2]
    rw [this, Set.ncard_empty]
  · unfold clo
    simp only
    congr 1
    ext i
    simp only [Set.mem_ofPred_eq]
    constructor
    · exact fun h => h.1
    · intro hS
      have := hG2 ⟨i, hS, rfl⟩
      exact ⟨hS, by linarith [neg_abs_le G2, abs_nonneg G1]⟩

end WPath

/-- **Crossing parity** (`w9-cross` with `w9-disjoint`): a black closed walk whose displacement is
not parallel to the period of a white periodic path with `μ₂ ≠ 0` is impossible. -/
theorem parity_false {u v : ℤ} {Wt Bk : ℤ × ℤ → Prop}
    (F : ∀ z z', Wt z → Bk z' → ¬ Pset u v (z - z')) (K : WPath u v Wt) (hμ : K.μ.2 ≠ 0)
    {l z0 : ℤ × ℤ} (hBk : ∀ z (t : ℤ), Bk (z + t • l) ↔ Bk z)
    (hwalk : ReflTransGen (Step u v Bk) z0 (z0 + l))
    (hdet : l.1 * K.μ.2 - l.2 * K.μ.1 ≠ 0) : False := by
  have hpath : ∀ a b, ReflTransGen (Step u v Bk) a b → K.clo a % 2 = K.clo b % 2 := by
    intro a b h
    induction h with
    | refl => rfl
    | tail _ hs ih => rw [ih]; exact K.clo_step F hμ hs
  have hshift : ∀ t : ℤ, ReflTransGen (Step u v Bk) (z0 + t • l) (z0 + (t + 1) • l) := by
    intro t
    have : ReflTransGen (Step u v Bk) (z0 + t • l) (z0 + l + t • l) :=
      ReflTransGen.lift (p := Step u v Bk) (fun z => z + t • l)
      (fun a b h => ⟨(hBk a t).2 h.1, (hBk b t).2 h.2.1, by
        simp only; rw [add_sub_add_right_eq_sub]; exact h.2.2⟩) _ _ hwalk
    have e : z0 + l + t • l = z0 + (t + 1) • l := by rw [add_smul, one_smul]; abel
    rwa [e] at this
  have hall : ∀ t : ℤ, K.clo (z0 + t • l) % 2 = K.clo z0 % 2 := by
    intro t
    induction t using Int.induction_on with
    | zero => simp
    | succ t ih => rw [← ih]; exact (hpath _ _ (hshift t)).symm
    | pred t ih =>
      rw [← ih]
      have := hpath _ _ (hshift (-(t : ℤ) - 1))
      rwa [show -(t : ℤ) - 1 + 1 = -(t : ℤ) by ring] at this
  set D := l.1 * K.μ.2 - l.2 * K.μ.1 with hD
  obtain ⟨G, hG⟩ := K.clo_far hμ z0.2
  have hN := K.N_odd hμ z0.2
  have hpt : ∀ j : ℤ, K.clo (z0.1 + j * D, z0.2) % 2 = K.clo z0 % 2 := by
    intro j
    have e : ((z0.1 + j * D, z0.2) : ℤ × ℤ) = (z0 + (j * K.μ.2) • l) + (-(j * l.2)) • K.μ := by
      ext <;> simp [hD] <;> ring
    rw [e, K.clo_add_smul, hall]
  set c : ℤ := |G| + |z0.1| + 1 with hc
  have hc0 : 0 ≤ c := by positivity
  have hD2 : 1 ≤ D * D := by
    have := mul_self_pos.2 hdet; omega
  have hcD : c ≤ c * D * D := by nlinarith
  have h1 := hpt (c * D)
  have h2 := hpt (-(c * D))
  rw [(hG _).1 (by nlinarith [le_abs_self G, neg_abs_le z0.1])] at h1
  have e3 : z0.1 + -(c * D) * D = z0.1 - c * D * D := by ring
  rw [e3, (hG _).2 (by linarith [le_abs_self z0.1, abs_nonneg G, le_abs_self G])] at h2
  omega

/-- A walk as a sequence. -/
theorem rtg_seq {α : Type*} {r : α → α → Prop} {a b : α} (h : ReflTransGen r a b) :
    ∃ (n : ℕ) (q : ℕ → α), q 0 = a ∧ q n = b ∧ ∀ i < n, r (q i) (q (i + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | @tail b c _ hbc ih =>
    obtain ⟨n, q, h0, hn, hs⟩ := ih
    refine ⟨n + 1, fun i => if i ≤ n then q i else c, by simp [h0], by simp, fun i hi => ?_⟩
    by_cases hin : i + 1 ≤ n
    · simp only [show i ≤ n by omega, hin, if_true]; exact hs i (by omega)
    · have : i = n := by omega
      subst this
      simp only [le_refl, if_true, hin, if_false, hn]
      exact hbc

/-- A closed walk with displacement `μ ≠ 0` gives a periodic path. -/
theorem wpath_of {u v : ℤ} {Wt : ℤ × ℤ → Prop} {w0 μ : ℤ × ℤ} (hμ : μ ≠ 0)
    (hW : ∀ z (t : ℤ), Wt (z + t • μ) ↔ Wt z) (h : ReflTransGen (Step u v Wt) w0 (w0 + μ)) :
    ∃ K : WPath u v Wt, K.μ = μ := by
  obtain ⟨n, q, h0, hn, hs⟩ := rtg_seq h
  have npos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with e | e
    · subst e; rw [h0] at hn
      exact absurd (by simpa using hn.symm) hμ
    · exact e
  have hwq : ∀ i ≤ n, Wt (q i) := by
    intro i hi
    rcases Nat.lt_or_ge i n with h | h
    · exact (hs i h).1
    · have : i = n := by omega
      subst this
      have := (hs (i - 1) (by omega)).2.1
      rwa [Nat.sub_add_cancel (by omega)] at this
  have hn' : (0 : ℤ) < n := by exact_mod_cast npos
  refine ⟨⟨fun i => q (i % n).toNat + (i / n) • μ, n, μ, npos, ?_, ?_, ?_⟩, rfl⟩
  · intro i
    have hmod := Int.emod_nonneg i hn'.ne'
    have hlt := Int.emod_lt_of_pos i hn'
    obtain ⟨e2, e1⟩ := (Int.ediv_emod_unique (a := i + n) (r := i % n) (q := i / n + 1) hn').2
      ⟨by have := Int.emod_add_mul_ediv i n; linarith, hmod, hlt⟩
    rw [e1, e2, add_smul, one_smul, add_assoc]
  · intro i
    rw [hW]
    apply hwq
    have := Int.emod_lt_of_pos i hn'
    omega
  · intro i
    have hmod := Int.emod_nonneg i hn'.ne'
    have hlt := Int.emod_lt_of_pos i hn'
    have hdec := Int.emod_add_mul_ediv i n
    rcases lt_or_eq_of_le (show i % n + 1 ≤ n by omega) with hc | hc
    · obtain ⟨e2, e1⟩ := (Int.ediv_emod_unique (a := i + 1) (r := i % n + 1) (q := i / n) hn').2
        ⟨by linarith, by omega, hc⟩
      rw [e1, e2, add_sub_add_right_eq_sub]
      have := (hs (i % n).toNat (by omega)).2.2
      rwa [show (i % ↑n + 1).toNat = (i % ↑n).toNat + 1 by omega]
    · obtain ⟨e2, e1⟩ := (Int.ediv_emod_unique (a := i + 1) (r := 0) (q := i / n + 1) hn').2
        ⟨by linarith, le_refl _, hn'⟩
      rw [e1, e2]
      have := (hs (i % n).toNat (by omega)).2.2
      rw [show (i % ↑n).toNat + 1 = n by omega, hn] at this
      have e3 : q (Int.toNat 0) + (i / ↑n + 1) • μ - (q (i % ↑n).toNat + (i / ↑n) • μ) =
          w0 + μ - q (i % ↑n).toNat := by
        rw [add_smul, one_smul]; simp only [Int.toNat_zero, h0]; abel
      rw [e3]; exact this

/-- **Lemma `w9-line`.** -/
theorem line {u v : ℤ} {Wt Bk : ℤ × ℤ → Prop} (F : ∀ z z', Wt z → Bk z' → ¬ Pset u v (z - z'))
    {l μ zb zw : ℤ × ℤ} (hB : ∀ z (t : ℤ), Bk (z + t • l) ↔ Bk z)
    (hW : ∀ z (t : ℤ), Wt (z + t • μ) ↔ Wt z)
    (hbw : ReflTransGen (Step u v Bk) zb (zb + l)) (hww : ReflTransGen (Step u v Wt) zw (zw + μ)) :
    l.1 * μ.2 - l.2 * μ.1 = 0 := by
  by_contra hdet
  by_cases hμ2 : μ.2 = 0
  · have hl2 : l.2 ≠ 0 := by intro h; apply hdet; rw [hμ2, h]; ring
    have hl0 : -l ≠ 0 := by
      intro h; apply hl2; have := congrArg Prod.snd h; simpa using this
    have F' : ∀ z z', (fun w => Bk (-w)) z → (fun w => Wt (-w)) z' → ¬ Pset u v (z - z') := by
      intro z z' h1 h2
      have := F (-z') (-z) h2 h1
      rwa [show -z' - -z = z - z' by abel] at this
    have negwalk : ∀ {K : ℤ × ℤ → Prop} {a b : ℤ × ℤ}, ReflTransGen (Step u v K) a b →
        ReflTransGen (Step u v (fun w => K (-w))) (-a) (-b) := by
      intro K a b h
      exact (ReflTransGen.lift (p := Step u v (fun w => K (-w))) (fun z => -z)
        (fun a b h => ⟨by simpa using h.1, by simpa using h.2.1, by
          simp only; rw [show -b - -a = -(b - a) by abel, dstep_neg]; exact h.2.2⟩) _ _ h :)
    have hW' : ∀ z (t : ℤ), (fun w => Bk (-w)) (z + t • (-l)) ↔ (fun w => Bk (-w)) z := by
      intro z t
      simp only
      rw [show -(z + t • -l) = -z + t • l by rw [smul_neg]; abel]
      exact hB _ t
    have hB' : ∀ z (t : ℤ), (fun w => Wt (-w)) (z + t • (-μ)) ↔ (fun w => Wt (-w)) z := by
      intro z t
      simp only
      rw [show -(z + t • -μ) = -z + t • μ by rw [smul_neg]; abel]
      exact hW _ t
    obtain ⟨K, hK⟩ := wpath_of hl0 hW' (by have := negwalk hbw; rwa [neg_add] at this)
    refine parity_false F' K (by rw [hK]; simpa using hl2) hB' (z0 := -zw)
      (by have := negwalk hww; rwa [neg_add] at this) ?_
    rw [hK]; simp only [Prod.fst_neg, Prod.snd_neg]
    intro h; apply hdet; linarith
  · have hμ0 : μ ≠ 0 := by intro h; apply hμ2; rw [h]; rfl
    obtain ⟨K, hK⟩ := wpath_of hμ0 hW hww
    exact parity_false F K (by rw [hK]; exact hμ2) hB hbw (by rw [hK]; exact hdet)

end BridgePlan.Finite.Torus
