import P.Bridge.HalfA.Sparse

-- ===== GapPos =====

/-!
# HIGHGAP, positive `q`: the exact defect budget (HIGHGAP l.29–46)

Finite form, with the path count `d_X ≥ h_X − 1` (HIGHGAP l.21–25, the asymptotic part) as a
hypothesis `ε_X = d_X − h_X + 1 ≥ 0`. For `q > 0` (so `a = 0`), `u_X = |S_X ∩ [q − D_X, q]|`,
`λ_X = D_X + 1 − u_X + P⁺_X − f_X ≥ 0` (high sums `≤ D_X` avoid `S_X + m_X`; larger ones are low holes),
`β_X = e_X + ε_{X+1} + ε_{X+2}`:
`β_X + θ_X + λ_X + u_X + ΣP⁺ + σ_{X+1} + σ_{X+2} = 2h_X − h_{X+1} − h_{X+2} + 1`, summing to (C):
`Σ(β + θ + λ + u) + 3ΣP⁺ + 2Σσ = 3`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

def eps (c : LiftCfg p) (N : ℤ) (i : Fin 3) : ℤ := c.dd N i - c.hc N i + 1
def bg (c : LiftCfg p) (N : ℤ) (i : Fin 3) : ℤ := c.ee i + c.eps N (i + 1) + c.eps N (i + 2)
def ug (c : LiftCfg p) (i : Fin 3) : ℤ :=
  ((c.S i).filter (fun x => c.q - c.D i ≤ x ∧ x ≤ c.q)).card
def lam (c : LiftCfg p) (N : ℤ) (i : Fin 3) : ℤ := c.D i + 1 - c.ug i + c.Pp N i - (c.Fs N i).card

theorem aa_of_pos (hq : 0 < c.q) : c.aa = 0 := by unfold aa; omega

theorem lam_nonneg (hN : c.Cut N) (hsp : c.Sparse N) (hq : 0 < c.q) (i : Fin 3) : 0 ≤ c.lam N i := by
  classical
  have ha := aa_of_pos hq
  have hmq := m_add_qp (c := c) i
  rw [ha] at hmq
  have hD := c.D_eq i
  have hDn := hN.hDnn i
  have hmi : c.m i = c.q' - c.L i := rfl
  have hq' : c.q' = c.L i + c.L (i + 1) + c.L (i + 2) - p - c.q := by
    unfold q' P; fin_cases i <;> simp <;> ring
  -- high sums above `D`: low holes after `q`
  have k2 : ((c.Fs N i).filter (fun s => ¬ s ≤ c.D i)).card ≤
      ((Icc c.qp (N - c.m i)).filter (· ∉ c.S i)).card := by
    apply card_le_card_of_injOn (fun s => s - c.m i)
    · intro s hs
      simp only [coe_filter, Fs, Set.mem_ofPred_eq] at hs
      obtain ⟨a, ha', b, hb, rfl⟩ := mem_add.1 hs.1
      have ha2 := hsp _ a ha'; have hb2 := hsp _ b hb
      simp only [defic, mem_filter, mem_image] at ha' hb
      obtain ⟨⟨y, hy, rfl⟩, -⟩ := ha'
      obtain ⟨⟨z, hz, rfl⟩, -⟩ := hb
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq]
      refine ⟨⟨by omega, by omega⟩, fun hx => ?_⟩
      exact c.avoid' i hx hy hz (by rw [show c.L (i + 1) - y + (c.L (i + 2) - z) - c.m i + y + z - c.q = p by omega])
    · intro a _ b _ h; simp only at h; omega
  -- high sums `≤ D`: avoid `S_X ∩ [q − D, q] + m`
  set U := ((c.S i).filter (fun x => c.q - c.D i ≤ x ∧ x ≤ c.q)).image (fun x => x + c.m i)
  have hU : U.card = c.ug i := by
    unfold ug; exact_mod_cast card_image_of_injective _ (fun a b h => by simpa using h)
  have k1 : (c.Fs N i).filter (· ≤ c.D i) ∪ U ⊆ Icc 0 (c.D i) := by
    intro s hs
    simp only [mem_union, mem_filter, U, mem_image] at hs
    rcases hs with ⟨hs, hle⟩ | ⟨x, ⟨hx, h1, h2⟩, rfl⟩
    · obtain ⟨a, ha', b, hb, rfl⟩ := mem_add.1 hs
      have := (defic_mem hN ha').1; have := (defic_mem hN hb).1
      simp only [mem_Icc]; omega
    · simp only [mem_Icc]; omega
  have kd : Disjoint ((c.Fs N i).filter (· ≤ c.D i)) U := by
    rw [disjoint_left]; intro s hs hsU
    simp only [mem_filter, U, mem_image] at hs hsU
    obtain ⟨x, ⟨hx, -, -⟩, rfl⟩ := hsU
    obtain ⟨a, ha', b, hb, hab⟩ := mem_add.1 hs.1
    simp only [defic, mem_filter, mem_image] at ha' hb
    obtain ⟨⟨y, hy, rfl⟩, -⟩ := ha'
    obtain ⟨⟨z, hz, rfl⟩, -⟩ := hb
    exact c.avoid' i hx hy hz (by rw [show x + y + z - c.q = p by omega])
  have k1' := card_le_card k1
  rw [card_union_of_disjoint kd, Int.card_Icc] at k1'
  have s1 := card_filter_add_card_filter_not (s := c.Fs N i) (· ≤ c.D i)
  unfold lam Pp holes
  rw [← hU]
  omega

/-- Per-side identity of HIGHGAP (positive `q`). -/
theorem gap_identity (hN : c.Cut N) (hq : 0 < c.q) (i : Fin 3) :
    c.bg N i + c.th N i + c.lam N i + c.ug i + (c.Pp N 0 + c.Pp N 1 + c.Pp N 2) +
      c.sig (i + 1) + c.sig (i + 2) = 2 * c.hc N i - c.hc N (i + 1) - c.hc N (i + 2) + 1 := by
  have ha := aa_of_pos hq
  have hD := D_from_E (c := c) i
  have e1 := cut_identity hN (i + 1)
  have e2 := cut_identity hN (i + 2)
  rw [fin3_11, fin3_12] at e1
  rw [fin3_21, fin3_22] at e2
  have hsum : c.Pp N 0 + c.Pp N 1 + c.Pp N 2 = c.Pp N i + c.Pp N (i + 1) + c.Pp N (i + 2) := by
    fin_cases i <;> simp <;> ring
  rw [hsum]
  unfold bg eps th lam hc gg at *
  rw [ha] at e1 e2
  linarith

/-- `D_X` in terms of the counts (HIGHGAP (A), positive `q`). -/
theorem gap_D (hN : c.Cut N) (hq : 0 < c.q) (i : Fin 3) :
    c.D i = 2 * c.hc N i - 1 - c.Pp N i - (c.Pp N 0 + c.Pp N 1 + c.Pp N 2) - c.sig (i + 1) -
      c.sig (i + 2) - c.bg N i := by
  have ha := aa_of_pos hq
  have hD := D_from_E (c := c) i
  have e1 := cut_identity hN (i + 1)
  have e2 := cut_identity hN (i + 2)
  rw [fin3_11, fin3_12] at e1
  rw [fin3_21, fin3_22] at e2
  have hsum : c.Pp N 0 + c.Pp N 1 + c.Pp N 2 = c.Pp N i + c.Pp N (i + 1) + c.Pp N (i + 2) := by
    fin_cases i <;> simp <;> ring
  rw [hsum]
  unfold bg eps hc gg at *
  rw [ha] at e1 e2
  linarith

/-- Upward closure along `[0, q]`. -/
theorem int_up (P : ℤ → Prop) (q : ℤ) (h0 : P 0) (hs : ∀ k, 0 ≤ k → k < q → P k → P (k + 1)) :
    ∀ k, 0 ≤ k → k ≤ q → P k := by
  have key : ∀ n : ℕ, (n : ℤ) ≤ q → P n := by
    intro n
    induction n with
    | zero => intro _; exact h0
    | succ n ih => intro hn; push_cast; exact hs n (by omega) (by omega) (ih (by omega))
  intro k hk hkq
  have := key k.toNat (by omega)
  rwa [Int.toNat_of_nonneg hk] at this

/-- A subset of `[0, q]` (`q` even) of size `q/2` with no two elements summing to `q` meets every
pair `{j, q − j}`, `0 ≤ j < q/2`. -/
theorem pair_meet (S : Finset ℤ) (q : ℤ) (hS : ∀ x ∈ S, 0 ≤ x ∧ x ≤ q) (hcard : 2 * (S.card : ℤ) = q)
    (hno : ∀ a ∈ S, ∀ b ∈ S, a + b ≠ q) (j : ℤ) (hj0 : 0 ≤ j) (hj : 2 * j < q) :
    j ∈ S ∨ q - j ∈ S := by
  classical
  set f := fun x : ℤ => min x (q - x)
  have hsub : S.image f ⊆ Icc 0 (q / 2 - 1) := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    have := hS x hx; have hxx := hno x hx x hx
    simp only [f, mem_Icc]; constructor <;> omega
  have hinj : Set.InjOn f S := by
    intro a ha b hb hab
    have h1 := hno a ha b hb; have h2 := hno a ha a ha; have h3 := hno b hb b hb
    simp only [f] at hab; omega
  have hc : (S.image f).card = (Icc 0 (q / 2 - 1)).card := by
    apply le_antisymm (card_le_card hsub)
    rw [card_image_of_injOn hinj]
    have := Int.card_Icc 0 (q / 2 - 1)
    omega
  have heq := eq_of_subset_of_card_le hsub (le_of_eq hc.symm)
  have hjm : j ∈ S.image f := by rw [heq]; simp only [mem_Icc]; omega
  obtain ⟨x, hx, hfx⟩ := mem_image.1 hjm
  simp only [f] at hfx
  rcases min_choice x (q - x) with h | h <;> rw [h] at hfx
  · left; rwa [← hfx]
  · right; rwa [show q - j = x by omega]

/-- Common facts for the positive-`q` analysis of HIGHGAP. -/
structure GapFacts (c : LiftCfg p) (N : ℤ) : Prop where
  hN : c.Cut N
  hsp : c.Sparse N
  hq : 0 < c.q
  hpath : ∀ i, 0 ≤ c.eps N i
  e_nonneg : ∀ i, 0 ≤ c.ee i
  D_odd : Odd (c.D 0 + c.D 1 + c.D 2)
  three : ∃ i0, 3 ≤ (c.Fs N i0).card

theorem GapFacts.bg_nonneg (F : c.GapFacts N) (i : Fin 3) : 0 ≤ c.bg N i := by
  have := F.e_nonneg i; have := F.hpath (i + 1); have := F.hpath (i + 2); unfold bg; omega

theorem ug_nonneg (i : Fin 3) : 0 ≤ c.ug i := by unfold ug; exact Int.natCast_nonneg _

/-- The case `Σσ = 1` of HIGHGAP l.55 is impossible. -/
theorem gap_sig_one (F : c.GapFacts N) (W : Fin 3) (hsW : c.sig W = 1) (hs1 : c.sig (W + 1) = 0)
    (hs2 : c.sig (W + 2) = 0) : False := by
  classical
  have hN := F.hN; have hq := F.hq
  obtain ⟨d1, d2, d12⟩ := distinct3 W
  have g0 := gap_identity hN hq W
  have g1 := gap_identity hN hq (W + 1)
  have g2 := gap_identity hN hq (W + 2)
  rw [fin3_11, fin3_12] at g1; rw [fin3_21, fin3_22] at g2
  have hsP := sum3 (c.Pp N) W (W + 1) (W + 2) d1 d2 d12
  have P0 := Pp_nonneg (c := c) (N := N) W; have P1 := Pp_nonneg (c := c) (N := N) (W + 1)
  have P2 := Pp_nonneg (c := c) (N := N) (W + 2)
  have b0 := F.bg_nonneg W; have b1 := F.bg_nonneg (W + 1); have b2 := F.bg_nonneg (W + 2)
  have t0 := th_nonneg hN W; have t1 := th_nonneg hN (W + 1); have t2 := th_nonneg hN (W + 2)
  have l0 := lam_nonneg hN F.hsp hq W; have l1 := lam_nonneg hN F.hsp hq (W + 1)
  have l2 := lam_nonneg hN F.hsp hq (W + 2)
  have u0 := ug_nonneg (c := c) W; have u1 := ug_nonneg (c := c) (W + 1)
  have u2 := ug_nonneg (c := c) (W + 2)
  rw [hs1, hs2] at g0; rw [hs2, hsW] at g1; rw [hsW, hs1] at g2
  have hP0 : c.Pp N 0 + c.Pp N 1 + c.Pp N 2 = 0 := by omega
  have hh1 : c.hc N (W + 1) = c.hc N W := by omega
  have hh2 : c.hc N (W + 2) = c.hc N W := by omega
  have hug1 : c.ug (W + 1) = 0 := by omega
  have hbg1 : c.bg N (W + 1) = 0 := by omega
  have hPW1 : c.Pp N (W + 1) = 0 := by omega
  -- `h ≥ 2`
  obtain ⟨i0, h3⟩ := F.three
  have hmul := Fs_card_le_mul (c := c) (N := N) i0
  have hpos := hc_pos hN W
  have hall : ∀ i, c.hc N i = c.hc N W := by
    intro i
    have : i = W ∨ i = W + 1 ∨ i = W + 2 := by fin_cases W <;> fin_cases i <;> simp
    rcases this with rfl | rfl | rfl <;> omega
  rw [hall (i0 + 1), hall (i0 + 2)] at hmul
  have h2 : 2 ≤ c.hc N W := by
    by_contra hlt; have : c.hc N W = 1 := by omega
    rw [this] at hmul; push_cast at h3; omega
  -- `D_{W+1} = 2h − 2 ≥ 2`
  have hD1 := gap_D hN hq (W + 1)
  rw [fin3_11, fin3_12, hs2, hsW, hP0, hPW1, hbg1, hh1] at hD1
  have hDn := hN.hDnn (W + 1)
  -- `q > D_{W+1}` and `q − 1 ∉ S_{W+1}`
  have hfilt : ∀ x, x ∈ c.S (W + 1) → c.q - c.D (W + 1) ≤ x → x ≤ c.q → False := by
    intro x hx h1 h2'
    have hm : x ∈ (c.S (W + 1)).filter (fun x => c.q - c.D (W + 1) ≤ x ∧ x ≤ c.q) :=
      mem_filter.2 ⟨hx, h1, h2'⟩
    have := card_pos.2 ⟨x, hm⟩
    unfold ug at hug1; omega
  have hqD : c.D (W + 1) < c.q := by
    by_contra hle; push Not at hle
    exact hfilt 0 (c.zero_mem _) (by omega) (by omega)
  have hq1 : c.q - 1 ∉ c.S (W + 1) := fun h => hfilt _ h (by omega) (by omega)
  -- complement relations on `[0, q]`
  have rel2 : ∀ x, 0 ≤ x → x ≤ c.q → (x ∈ c.S (W + 2) ↔ c.q - x ∉ c.S W) := by
    intro x h0 h1
    have := sig_zero_iff hq.le (W + 1) hs1 x h0 h1
    rwa [fin3_11, fin3_12] at this
  have rel1 : ∀ x, 0 ≤ x → x ≤ c.q → (x ∈ c.S (W + 1) ↔ c.q - x ∉ c.S W) := by
    intro x h0 h1
    have := sig_zero_iff hq.le (W + 2) hs2 (c.q - x) (by omega) (by omega)
    rw [fin3_21, fin3_22, show c.q - (c.q - x) = x by ring] at this
    constructor
    · intro hx hw; exact (this.1 hw) hx
    · intro hw; by_contra hx; exact hw (this.2 hx)
  -- `Sl (W+1) = Sl (W+2)`, size `q/2`, no two summing to `q`
  have hSl : c.Sl (W + 1) = c.Sl (W + 2) := by
    ext x; simp only [Sl, mem_filter]
    constructor
    · rintro ⟨hx, hxq⟩; have := (c.sub _ x hx).1
      exact ⟨(rel2 x this hxq).2 ((rel1 x this hxq).1 hx), hxq⟩
    · rintro ⟨hx, hxq⟩; have := (c.sub _ x hx).1
      exact ⟨(rel1 x this hxq).2 ((rel2 x this hxq).1 hx), hxq⟩
  have hsig := hsW
  unfold sig qp at hsig
  rw [← hSl] at hsig
  have hcard : 2 * ((c.Sl (W + 1)).card : ℤ) = c.q := by omega
  have hno : ∀ a ∈ c.Sl (W + 1), ∀ b ∈ c.Sl (W + 1), a + b ≠ c.q := by
    intro a ha b hb hab
    have hb' : b ∈ c.Sl (W + 2) := hSl ▸ hb
    simp only [Sl, mem_filter] at ha hb'
    exact c.avoid' W (c.zero_mem W) ha.1 hb'.1 (by rw [show 0 + a + b - c.q = 0 by omega]; simp)
  have hmeet := pair_meet (c.Sl (W + 1)) c.q
    (fun x hx => by simp only [Sl, mem_filter] at hx; exact ⟨(c.sub _ x hx.1).1, hx.2⟩) hcard hno 1
    (by norm_num) (by omega)
  have h1in : (1 : ℤ) ∈ c.S (W + 1) := by
    rcases hmeet with h | h
    · simp only [Sl, mem_filter] at h; exact h.1
    · simp only [Sl, mem_filter] at h; exact absurd h.1 hq1
  -- `S_W` is closed under `+1` below `q`, so `q ∈ S_W`
  have hclose : ∀ k, 0 ≤ k → k ≤ c.q → k ∈ c.S W := by
    apply int_up (fun k => k ∈ c.S W) c.q (c.zero_mem W)
    intro k hk hkq hkS
    by_contra hk1
    have hz : c.q - (k + 1) ∈ c.S (W + 2) :=
      (rel2 _ (by omega) (by omega)).2 (by rwa [show c.q - (c.q - (k + 1)) = k + 1 by ring])
    exact c.avoid' W hkS h1in hz (by rw [show k + 1 + (c.q - (k + 1)) - c.q = 0 by ring]; simp)
  have hqW := hclose c.q hq.le le_rfl
  exact ((rel1 0 le_rfl hq.le).1 (c.zero_mem _)) (by simpa using hqW)

set_option maxHeartbeats 3000000 in
/-- The case `Σσ = 0` of HIGHGAP l.47–51: `q = 1`, equal `h ≥ 2`, and all the defects vanish. -/
theorem gap_sig_zero (F : c.GapFacts N) (hs : ∀ i, c.sig i = 0) :
    c.q = 1 ∧ (∀ i, c.Pp N i = 0) ∧ (∀ i, c.th N i = 0) ∧ (∀ i, c.bg N i = 0) ∧ (∀ i, c.lam N i = 0) ∧
      (∀ i, c.ug i = 1) ∧ (∀ i, c.hc N i = c.hc N 0) ∧ 2 ≤ c.hc N 0 ∧
      (∀ i, c.D i = 2 * c.hc N 0 - 1) := by
  classical
  have hN := F.hN; have hq := F.hq
  -- the three low sets agree on `[0, q]`
  have r : ∀ i : Fin 3, ∀ x, 0 ≤ x → x ≤ c.q → (x ∈ c.S (i + 1) ↔ c.q - x ∉ c.S (i + 2)) :=
    fun i x h0 h1 => sig_zero_iff hq.le i (hs i) x h0 h1
  have r0 := r 0; have r1 := r 1; have r2 := r 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at r0 r1 r2
  have e01 : ∀ x, 0 ≤ x → x ≤ c.q → (x ∈ c.S 0 ↔ x ∈ c.S 1) := by
    intro x h0 h1
    have a := r1 (c.q - x) (by omega) (by omega)
    rw [show c.q - (c.q - x) = x by ring] at a
    rw [r0 x h0 h1]; constructor
    · intro hx hz; exact (a.1 hz) hx
    · intro hz; by_contra hx; exact hz (a.2 hx)
  have e02 : ∀ x, 0 ≤ x → x ≤ c.q → (x ∈ c.S 0 ↔ x ∈ c.S 2) := by
    intro x h0 h1
    have a := r2 (c.q - x) (by omega) (by omega)
    rw [show c.q - (c.q - x) = x by ring] at a
    rw [r1 x h0 h1]; constructor
    · intro hx hz; exact (a.1 hz) ((e01 x h0 h1).1 hx)
    · intro hz; by_contra hx; exact hz (a.2 (fun h => hx ((e01 x h0 h1).2 h)))
  have R : ∀ x, 0 ≤ x → x ≤ c.q → (x ∈ c.S 0 ↔ c.q - x ∉ c.S 0) := by
    intro x h0 h1
    rw [r2 x h0 h1, ← e01 _ (by omega) (by omega)]
  have Add : ∀ a b, 0 ≤ a → 0 ≤ b → a + b ≤ c.q → a ∈ c.S 0 → b ∈ c.S 0 → a + b ∈ c.S 0 := by
    intro a b ha hb hab haS hbS
    by_contra hn
    have hz : c.q - (a + b) ∈ c.S 0 := by
      by_contra hz; exact hn ((R _ (by omega) hab).2 hz)
    exact c.avoid a haS b ((e01 b hb (by omega)).1 hbS) _ ((e02 _ (by omega) (by omega)).1 hz)
      (by rw [show a + b + (c.q - (a + b)) - c.q = 0 by ring]; simp)
  have h0S := c.zero_mem 0
  have hqS : c.q ∉ c.S 0 := fun h => ((R c.q hq.le le_rfl).1 h) (by simpa using h0S)
  have h1S : (1 : ℤ) ∉ c.S 0 := by
    intro h1
    have := int_up (fun k => k ∈ c.S 0) c.q h0S
      (fun k hk hkq hkS => Add k 1 hk (by norm_num) (by omega) hkS h1) c.q hq.le le_rfl
    exact hqS this
  have hq1 : c.q - 1 ∈ c.S 0 := by
    by_contra h; exact h1S ((R 1 (by norm_num) (by omega)).2 (by simpa using h))
  have hq1i : ∀ i, c.q - 1 ∈ c.S i := by
    intro i; fin_cases i
    · exact hq1
    · exact (e01 _ (by omega) (by omega)).1 hq1
    · exact (e02 _ (by omega) (by omega)).1 hq1
  have ugpos : ∀ i, 1 ≤ c.D i → 1 ≤ c.ug i := by
    intro i hD
    have hm : c.q - 1 ∈ (c.S i).filter (fun x => c.q - c.D i ≤ x ∧ x ≤ c.q) :=
      mem_filter.2 ⟨hq1i i, by omega, by omega⟩
    have := card_pos.2 ⟨_, hm⟩
    unfold ug; omega
  -- identities
  have g0 := gap_identity hN hq 0; have g1 := gap_identity hN hq 1; have g2 := gap_identity hN hq 2
  have D0 := gap_D hN hq 0; have D1 := gap_D hN hq 1; have D2 := gap_D hN hq 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, hs] at g0 g1 g2 D0 D1 D2
  have P0 := Pp_nonneg (c := c) (N := N) 0; have P1 := Pp_nonneg (c := c) (N := N) 1
  have P2 := Pp_nonneg (c := c) (N := N) 2
  have b0 := F.bg_nonneg 0; have b1 := F.bg_nonneg 1; have b2 := F.bg_nonneg 2
  have t0 := th_nonneg hN 0; have t1 := th_nonneg hN 1; have t2 := th_nonneg hN 2
  have l0 := lam_nonneg hN F.hsp hq 0; have l1 := lam_nonneg hN F.hsp hq 1
  have l2 := lam_nonneg hN F.hsp hq 2
  have u0 := ug_nonneg (c := c) 0; have u1 := ug_nonneg (c := c) 1; have u2 := ug_nonneg (c := c) 2
  have dn0 := hN.hDnn 0; have dn1 := hN.hDnn 1; have dn2 := hN.hDnn 2
  have hp0 := hc_pos hN 0; have hp1 := hc_pos hN 1; have hp2 := hc_pos hN 2
  have up0 := ugpos 0; have up1 := ugpos 1; have up2 := ugpos 2
  obtain ⟨k, hk⟩ := F.D_odd
  -- some `D ≥ 1`, so `ΣP⁺ = 0`; then all `h` are equal
  have hP : c.Pp N 0 + c.Pp N 1 + c.Pp N 2 = 0 := by omega
  have hh : c.hc N 1 = c.hc N 0 ∧ c.hc N 2 = c.hc N 0 := by omega
  -- `h ≥ 2`
  obtain ⟨i0, h3⟩ := F.three
  have hmul := Fs_card_le_mul (c := c) (N := N) i0
  have hall : ∀ i, c.hc N i = c.hc N 0 := by intro i; fin_cases i <;> simp <;> omega
  rw [hall (i0 + 1), hall (i0 + 2)] at hmul
  have h2 : 2 ≤ c.hc N 0 := by
    by_contra hlt; have : c.hc N 0 = 1 := by omega
    rw [this] at hmul; push_cast at h3; omega
  have hz : c.ug 0 = 1 ∧ c.ug 1 = 1 ∧ c.ug 2 = 1 ∧ c.bg N 0 = 0 ∧ c.bg N 1 = 0 ∧ c.bg N 2 = 0 ∧
      c.th N 0 = 0 ∧ c.th N 1 = 0 ∧ c.th N 2 = 0 ∧ c.lam N 0 = 0 ∧ c.lam N 1 = 0 ∧ c.lam N 2 = 0 := by
    omega
  -- `q ≤ 2`
  have hq3 : c.q ≤ 2 := by
    by_contra hq3; push Not at hq3
    have hD0 : c.D 0 = 2 * c.hc N 0 - 1 := by omega
    -- `q − 2, q − 3 ∉ S`
    have hnot : ∀ x, x ∈ c.S 0 → c.q - c.D 0 ≤ x → x ≤ c.q → x = c.q - 1 := by
      intro x hx h1 h2'
      by_contra hne
      have hsub : ({c.q - 1, x} : Finset ℤ) ⊆ (c.S 0).filter (fun x => c.q - c.D 0 ≤ x ∧ x ≤ c.q) := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact mem_filter.2 ⟨hq1, by omega, by omega⟩
        · exact mem_filter.2 ⟨hx, h1, h2'⟩
      have := card_le_card hsub
      rw [card_pair (Ne.symm hne)] at this
      unfold ug at hz; omega
    have h2S : (2 : ℤ) ∈ c.S 0 := by
      by_contra h
      have hm : c.q - 2 ∈ c.S 0 :=
        (R (c.q - 2) (by omega) (by omega)).2 (by rwa [show c.q - (c.q - 2) = 2 by ring])
      have := hnot _ hm (by omega) (by omega); omega
    have h3S : (3 : ℤ) ∈ c.S 0 := by
      by_contra h
      have hm : c.q - 3 ∈ c.S 0 :=
        (R (c.q - 3) (by omega) (by omega)).2 (by rwa [show c.q - (c.q - 3) = 3 by ring])
      have := hnot _ hm (by omega) (by omega); omega
    have hall2 : ∀ n : ℕ, (n : ℤ) + 3 ≤ c.q → ((n : ℤ) + 2 ∈ c.S 0 ∧ (n : ℤ) + 3 ∈ c.S 0) := by
      intro n
      induction n with
      | zero => intro _; simp only [Nat.cast_zero, zero_add]; exact ⟨h2S, h3S⟩
      | succ n ih =>
        intro hn
        obtain ⟨ha, hb⟩ := ih (by push_cast at hn; omega)
        push_cast
        refine ⟨by rw [show (n : ℤ) + 1 + 2 = n + 3 by ring]; exact hb, ?_⟩
        rw [show (n : ℤ) + 1 + 3 = (n + 2) + 2 by ring]
        exact Add _ 2 (by omega) (by norm_num) (by push_cast at hn; omega) ha h2S
    have := (hall2 (c.q - 3).toNat (by omega)).2
    rw [show ((c.q - 3).toNat : ℤ) + 3 = c.q by omega] at this
    exact hqS this
  -- `q = 2` is impossible by parity
  have hq1' : c.q = 1 := by
    by_contra hne
    have hq2 : c.q = 2 := by omega
    have hSl : c.Sl 1 = c.Sl 2 := by
      ext x; simp only [Sl, mem_filter]
      constructor
      · rintro ⟨hx, hxq⟩; have := (c.sub _ x hx).1
        exact ⟨(e02 x this hxq).1 ((e01 x this hxq).2 hx), hxq⟩
      · rintro ⟨hx, hxq⟩; have := (c.sub _ x hx).1
        exact ⟨(e01 x this hxq).1 ((e02 x this hxq).2 hx), hxq⟩
    have hs0 := hs 0
    unfold sig qp at hs0
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl] at hs0
    rw [hSl] at hs0; omega
  refine ⟨hq1', fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, hall, h2,
    fun i => ?_⟩ <;> fin_cases i <;> simp <;> omega

end LiftCfg




end BridgePlan.HalfA

namespace BridgePlan.HalfA

open LowDensity

/-- Parity of `Σ D` and `e ≥ 0` for a lifted extremal failure. -/
theorem odd_D_of_lift {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)} (hE : Extremal A B C)
    (c : LiftCfg p) (hc : c.IsLiftOf (side A B C)) (hr : 0 ≤ trioR A B C) :
    Odd (c.D 0 + c.D 1 + c.D 2) ∧ ∀ i, 0 ≤ c.ee i := by
  have hrr := c.r_of_lift hc
  have hge := c.size_ge_of_lift hE hc
  have hp2 : p ≠ 2 := by
    intro hp2
    have h0 := hge 0; have h1 := hge 1; have h2 := hge 2
    unfold LiftCfg.r LiftCfg.sz at h0 h1 h2 hrr
    subst hp2; omega
  obtain ⟨kp, hkp⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
  refine ⟨⟨c.L 0 + c.L 1 + c.L 2 - 3 * kp - 2, ?_⟩, fun i => by have := hge i; unfold LiftCfg.ee; omega⟩
  unfold LiftCfg.D LiftCfg.P; push_cast [hkp]; ring

/-- **HIGHGAP, positive `q`** (HIGHGAP l.42–53, finite form): for a lifted extremal
failure (`r ≥ 10`) and an exact sparse cut `N` with the interior path count `d_X ≥ h_X − 1` on every
side, a positive forbidden lift forces `q = 1`, equal tip counts `h ≥ 2`, `D_X = 2h − 1`, and no
defects: `θ = λ = β = P⁺ = σ = 0`, `u = 1`. This is the input QUARTERTRANSFER l.65 reuses with arbitrary
tips. -/
theorem highgap_pos (hL3 : LossGeThreeStmt) {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}
    (hE : Extremal A B C) (c : LiftCfg p) (hc : c.IsLiftOf (side A B C)) (hr : 10 ≤ trioR A B C)
    (N : ℤ) (hN : c.Cut N) (hsp : c.Sparse N) (hq : 0 < c.q) (hpath : ∀ i, 0 ≤ c.eps N i) :
    c.q = 1 ∧ (∀ i, c.sig i = 0) ∧ (∀ i, c.Pp N i = 0) ∧ (∀ i, c.th N i = 0) ∧ (∀ i, c.bg N i = 0) ∧
      (∀ i, c.lam N i = 0) ∧ (∀ i, c.ug i = 1) ∧ (∀ i, c.hc N i = c.hc N 0) ∧ 2 ≤ c.hc N 0 ∧
      (∀ i, c.D i = 2 * c.hc N 0 - 1) := by
  obtain ⟨hodd, hen⟩ := odd_D_of_lift hE c hc (by omega)
  obtain ⟨i0, hi0⟩ := LiftCfg.exists_max c
  have h3 := LiftCfg.Fs_ge_three hN i0 (lastHoleLift_proved hL3 p A B C c hE hc hr i0 hi0)
  have F : c.GapFacts N := ⟨hN, hsp, hq, hpath, hen, hodd, ⟨i0, h3⟩⟩
  have g0 := LiftCfg.gap_identity hN hq 0
  have g1 := LiftCfg.gap_identity hN hq 1
  have g2 := LiftCfg.gap_identity hN hq 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at g0 g1 g2
  have b0 := F.bg_nonneg 0; have b1 := F.bg_nonneg 1; have b2 := F.bg_nonneg 2
  have t0 := LiftCfg.th_nonneg hN 0; have t1 := LiftCfg.th_nonneg hN 1
  have t2 := LiftCfg.th_nonneg hN 2
  have l0 := LiftCfg.lam_nonneg hN hsp hq 0; have l1 := LiftCfg.lam_nonneg hN hsp hq 1
  have l2 := LiftCfg.lam_nonneg hN hsp hq 2
  have u0 := LiftCfg.ug_nonneg (c := c) 0; have u1 := LiftCfg.ug_nonneg (c := c) 1
  have u2 := LiftCfg.ug_nonneg (c := c) 2
  have P0 := LiftCfg.Pp_nonneg (c := c) (N := N) 0; have P1 := LiftCfg.Pp_nonneg (c := c) (N := N) 1
  have P2 := LiftCfg.Pp_nonneg (c := c) (N := N) 2
  have s0 := LiftCfg.sig_nonneg (c := c) 0; have s1 := LiftCfg.sig_nonneg (c := c) 1
  have s2 := LiftCfg.sig_nonneg (c := c) 2
  rcases (show (c.sig 0 = 0 ∧ c.sig 1 = 0 ∧ c.sig 2 = 0) ∨ (c.sig 0 = 1 ∧ c.sig 1 = 0 ∧ c.sig 2 = 0) ∨
      (c.sig 1 = 1 ∧ c.sig 2 = 0 ∧ c.sig 0 = 0) ∨ (c.sig 2 = 1 ∧ c.sig 0 = 0 ∧ c.sig 1 = 0) by omega)
    with h | h | h | h
  · have hs : ∀ i, c.sig i = 0 := by intro i; fin_cases i <;> simp <;> omega
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := LiftCfg.gap_sig_zero F hs
    exact ⟨a1, hs, a2, a3, a4, a5, a6, a7, a8, a9⟩
  · exact (LiftCfg.gap_sig_one F 0 h.1 h.2.1 h.2.2).elim
  · exact (LiftCfg.gap_sig_one F 1 h.1 h.2.1 h.2.2).elim
  · exact (LiftCfg.gap_sig_one F 2 h.1 h.2.1 h.2.2).elim

end BridgePlan.HalfA

-- ===== GapNeg =====

/-!
# HIGHGAP, negative `q`: the budget (B) (HIGHGAP l.29–39, 57–60)

For `q < 0` (`a = −1 − q`, no low points through `q`): `λ⁻_X = m_X + P⁺_X − f_X ≥ 0` (a high sum `s`
forbids `s − m_X`, negative for `s < m_X`), and
`β_X + θ_X + λ⁻_X + ΣP⁺ = 2h_X − h_{X+1} − h_{X+2} + 2 + q`, summing to
`Σ(β + θ + λ⁻) + 3ΣP⁺ = 6 + 3q` (HIGHINTERVAL l.27 reuses exactly this).
-/

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

def lamN (c : LiftCfg p) (N : ℤ) (i : Fin 3) : ℤ := c.m i + c.Pp N i - (c.Fs N i).card

theorem aa_of_neg (hq : c.q < 0) : c.aa = -1 - c.q := by unfold aa; omega

theorem lamN_nonneg (hN : c.Cut N) (hsp : c.Sparse N) (hq : c.q < 0) (i : Fin 3) : 0 ≤ c.lamN N i := by
  classical
  have hmq := m_add_qp (c := c) i
  have ha := aa_of_neg hq
  have hqp : c.qp = 0 := by unfold qp; omega
  rw [ha, hqp] at hmq
  have hD := c.D_eq i
  have hmi : c.m i = c.q' - c.L i := rfl
  have hq' : c.q' = c.L i + c.L (i + 1) + c.L (i + 2) - p - c.q := by
    unfold q' P; fin_cases i <;> simp <;> ring
  -- high sums below `m`: at most `m` of them; above: low holes
  have k1 : ((c.Fs N i).filter (· < c.m i)).card ≤ (Icc 0 (c.m i - 1)).card := by
    apply card_le_card; intro s hs
    simp only [mem_filter] at hs
    obtain ⟨a, ha', b, hb, rfl⟩ := mem_add.1 hs.1
    have := (defic_mem hN ha').1; have := (defic_mem hN hb).1
    simp only [mem_Icc]; omega
  have k2 : ((c.Fs N i).filter (fun s => ¬ s < c.m i)).card ≤
      ((Icc c.qp (N - c.m i)).filter (· ∉ c.S i)).card := by
    apply card_le_card_of_injOn (fun s => s - c.m i)
    · intro s hs
      simp only [coe_filter, Fs, Set.mem_ofPred_eq] at hs
      obtain ⟨a, ha', b, hb, rfl⟩ := mem_add.1 hs.1
      have ha2 := hsp _ a ha'; have hb2 := hsp _ b hb
      simp only [defic, mem_filter, mem_image] at ha' hb
      obtain ⟨⟨y, hy, rfl⟩, -⟩ := ha'
      obtain ⟨⟨z, hz, rfl⟩, -⟩ := hb
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq]
      refine ⟨⟨by omega, by omega⟩, fun hx => ?_⟩
      exact c.avoid' i hx hy hz (by rw [show c.L (i + 1) - y + (c.L (i + 2) - z) - c.m i + y + z - c.q = p by omega])
    · intro a _ b _ h; simp only at h; omega
  rw [Int.card_Icc] at k1
  have s1 := card_filter_add_card_filter_not (s := c.Fs N i) (· < c.m i)
  have := hN.hDnn i
  unfold lamN Pp holes
  omega

/-- Per-side identity of HIGHGAP for negative `q`. -/
theorem gap_identity_neg (hN : c.Cut N) (hq : c.q < 0) (i : Fin 3) :
    c.bg N i + c.th N i + c.lamN N i + (c.Pp N 0 + c.Pp N 1 + c.Pp N 2) =
      2 * c.hc N i - c.hc N (i + 1) - c.hc N (i + 2) + 2 + c.q := by
  have ha := aa_of_neg hq
  have hD := D_from_E (c := c) i
  have e1 := cut_identity hN (i + 1)
  have e2 := cut_identity hN (i + 2)
  rw [fin3_11, fin3_12] at e1
  rw [fin3_21, fin3_22] at e2
  have hsig : ∀ j, c.sig j = 0 := by
    intro j
    have hS : ∀ k, c.Sl k = ∅ := by
      intro k; unfold Sl; rw [filter_eq_empty_iff]; intro x hx; have := (c.sub k x hx).1; omega
    unfold sig qp; rw [hS, hS]; simp; omega
  unfold gg at e1 e2
  simp only [hsig, zero_add] at e1 e2
  have hmi : c.m i = c.q' - c.L i := rfl
  have hDq : c.D i = c.m i + c.q := by unfold m q' D; ring
  have hsum : c.Pp N 0 + c.Pp N 1 + c.Pp N 2 = c.Pp N i + c.Pp N (i + 1) + c.Pp N (i + 2) := by
    fin_cases i <;> simp <;> ring
  rw [hsum]
  unfold bg eps th lamN hc at *
  rw [ha] at e1 e2
  linarith

/-- The total (B) of HIGHGAP for negative `q`. -/
theorem gap_total_neg (hN : c.Cut N) (hq : c.q < 0) :
    (c.bg N 0 + c.th N 0 + c.lamN N 0) + (c.bg N 1 + c.th N 1 + c.lamN N 1) +
      (c.bg N 2 + c.th N 2 + c.lamN N 2) + 3 * (c.Pp N 0 + c.Pp N 1 + c.Pp N 2) = 6 + 3 * c.q := by
  have i0 := gap_identity_neg hN hq 0
  have i1 := gap_identity_neg hN hq 1
  have i2 := gap_identity_neg hN hq 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at i0 i1 i2
  linarith

end LiftCfg

end BridgePlan.HalfA

-- ===== PathCount =====

/-!
# A path count for the interior slack (replaces HIGHGAP l.21–25 for the bound `d_X ≥ h_X − 1`)

If a point `y₀` of side `i+1` has every position `y₀ − s` (`s` a nonzero deficit of side `i` through the
cut) missing from side `i+1` and inside the middle domain `I_{i+1}`, these `h_i − 1` positions are
uncovered in the reflection test of `d_i` (a point of side `i+2` at the reflected position would form a
forbidden triple with `y₀` and `L_i − s`). So `d_i ≥ h_i − 1`. In HIGHGAP's setting `y₀` is the first
point of the side above a run of `max H_i` missing positions inside the essentially empty interval.
-/

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

theorem path_count (hN : c.Cut N) (i : Fin 3) (y₀ : ℤ) (hy₀ : y₀ ∈ c.S (i + 1))
    (hrun : ∀ s ∈ c.defic i 0 N, s ≠ 0 → y₀ - s ∉ c.S (i + 1) ∧ y₀ - s ∈ c.Imid N (i + 1)) :
    c.hc N i - 1 ≤ c.dd N i := by
  classical
  have hm1 : c.m (i + 1) = c.q' - c.L (i + 1) := rfl
  have hm2 : c.m (i + 2) = c.q' - c.L (i + 2) := rfl
  have hq' : c.q' = c.L i + c.L (i + 1) + c.L (i + 2) - p - c.q := by
    unfold q' P; fin_cases i <;> simp <;> ring
  set Y1 := (c.S (i + 1)).filter (· ∈ c.Imid N (i + 1))
  set Z1 := ((c.S (i + 2)).filter (· ∈ c.Imid N (i + 2))).image (fun z => p + c.q - c.L i - z)
  set U := ((c.defic i 0 N).erase 0).image (fun s => y₀ - s)
  have hZ1 : Z1.card = ((c.S (i + 2)).filter (· ∈ c.Imid N (i + 2))).card :=
    card_image_of_injective _ (fun a b h => by simpa using h)
  have hU : U.card = (c.defic i 0 N).card - 1 := by
    rw [card_image_of_injective _ (fun a b h => by simpa using h), card_erase_of_mem (zero_mem_defic hN i)]
  have hsub : Y1 ∪ Z1 ∪ U ⊆ c.Imid N (i + 1) := by
    intro x hx
    simp only [Y1, Z1, U, mem_union, mem_filter, mem_image, mem_erase] at hx
    rcases hx with (⟨_, h⟩ | ⟨z, ⟨_, hz⟩, rfl⟩) | ⟨s, ⟨hs0, hs⟩, rfl⟩
    · exact h
    · simp only [Imid, mem_Icc] at hz ⊢
      rw [hm1]; rw [hm2] at hz; constructor <;> omega
    · exact (hrun s hs hs0).2
  have d1 : Disjoint Y1 Z1 := by
    rw [disjoint_left]; intro x hx hx'
    simp only [Y1, Z1, mem_filter, mem_image] at hx hx'
    obtain ⟨z, ⟨hz, _⟩, rfl⟩ := hx'
    exact c.avoid' i (c.L_mem i) hx.1 hz ⟨1, by ring⟩
  have d2 : Disjoint (Y1 ∪ Z1) U := by
    rw [disjoint_left]; intro x hx hxU
    simp only [U, mem_image, mem_erase] at hxU
    obtain ⟨s, ⟨hs0, hs⟩, rfl⟩ := hxU
    rcases mem_union.1 hx with h | h
    · exact (hrun s hs hs0).1 (mem_filter.1 h).1
    · simp only [Z1, mem_image, mem_filter] at h
      obtain ⟨z, ⟨hz, _⟩, hzx⟩ := h
      simp only [defic, mem_filter, mem_image] at hs
      obtain ⟨⟨w, hwS, hw⟩, -⟩ := hs
      exact c.avoid' i hwS hy₀ hz ⟨1, by omega⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1, hZ1] at this
  have hY1 : Y1.card = ((c.S (i + 1)).filter (· ∈ c.Imid N (i + 1))).card := rfl
  have hpos : 1 ≤ (c.defic i 0 N).card := card_pos.2 ⟨0, zero_mem_defic hN i⟩
  unfold dd hc; omega

end LiftCfg

end BridgePlan.HalfA

-- ===== GapNegCore =====

/-!
# HIGHGAP, negative `q`: the final count (HIGHGAP l.57–63, finite form)

Inputs kept as hypotheses (the asymptotic parts of the source): the path count `ε_X ≥ 0` (l.21–25),
`ε_X ≥ 1` for a non-initial `H_X` (l.22, second claim), and the gap count of l.63: `ε_X ≥ 1` whenever
`H_X` is an initial interval with `h_X ≥ 2` and some other side `Y` has `H_Y` initial and `P_Y = 0`
(RUNTHREE plus the empty-then-full intervals give two internal gaps of `Y` inside `I_Y`). From (B):
`q ∈ {−1, −2}`, `Σε ≤ 1`, `P ≤ 1`; all `h ≥ 2` by LASTHOLE; hence a contradiction.
-/

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

/-- `H_i` is the initial interval `[0, h_i − 1]`. -/
def Init (c : LiftCfg p) (N : ℤ) (i : Fin 3) : Prop := c.defic i 0 N = Icc 0 (c.hc N i - 1)

theorem neg_budget (hN : c.Cut N) (hsp : c.Sparse N) (hq : c.q < 0) (hpath : ∀ i, 0 ≤ c.eps N i)
    (hen : ∀ i, 0 ≤ c.ee i) :
    -2 ≤ c.q ∧ 2 * (c.eps N 0 + c.eps N 1 + c.eps N 2) + 3 * (c.Pp N 0 + c.Pp N 1 + c.Pp N 2) ≤ 6 + 3 * c.q := by
  have T := gap_total_neg hN hq
  have t0 := th_nonneg hN 0; have t1 := th_nonneg hN 1; have t2 := th_nonneg hN 2
  have l0 := lamN_nonneg hN hsp hq 0; have l1 := lamN_nonneg hN hsp hq 1
  have l2 := lamN_nonneg hN hsp hq 2
  have P0 := Pp_nonneg (c := c) (N := N) 0; have P1 := Pp_nonneg (c := c) (N := N) 1
  have P2 := Pp_nonneg (c := c) (N := N) 2
  have e0 := hen 0; have e1 := hen 1; have e2 := hen 2
  have p0 := hpath 0; have p1 := hpath 1; have p2 := hpath 2
  have hb : c.bg N 0 + c.bg N 1 + c.bg N 2 = c.ee 0 + c.ee 1 + c.ee 2 + 2 * (c.eps N 0 + c.eps N 1 + c.eps N 2) := by
    unfold bg; simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]; ring
  constructor <;> linarith

theorem neg_tips (hN : c.Cut N) (hsp : c.Sparse N) (hq : c.q < 0) (hpath : ∀ i, 0 ≤ c.eps N i)
    (hen : ∀ i, 0 ≤ c.ee i) (i : Fin 3) :
    c.hc N (i + 1) + c.hc N (i + 2) ≤ 2 * c.hc N i + 1 := by
  have I := gap_identity_neg hN hq i
  have := (neg_budget hN hsp hq hpath hen).1
  have := th_nonneg hN i; have := lamN_nonneg hN hsp hq i
  have := Pp_nonneg (c := c) (N := N) 0; have := Pp_nonneg (c := c) (N := N) 1
  have := Pp_nonneg (c := c) (N := N) 2
  have := hen i; have := hpath (i + 1); have := hpath (i + 2)
  unfold bg at I; omega

theorem neg_tips_two (hN : c.Cut N) (hsp : c.Sparse N) (hq : c.q < 0) (hpath : ∀ i, 0 ≤ c.eps N i)
    (hen : ∀ i, 0 ≤ c.ee i) (h3 : ∃ i0, 3 ≤ (c.Fs N i0).card) (i : Fin 3) : 2 ≤ c.hc N i := by
  obtain ⟨i0, hi0⟩ := h3
  have a0 := neg_tips hN hsp hq hpath hen 0
  have a1 := neg_tips hN hsp hq hpath hen 1
  have a2 := neg_tips hN hsp hq hpath hen 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at a0 a1 a2
  have m := Fs_card_le_mul (c := c) (N := N) i0
  have q0 := hc_pos hN 0; have q1 := hc_pos hN 1; have q2 := hc_pos hN 2
  by_contra hlt
  have hone : c.hc N 0 = 1 ∨ c.hc N 1 = 1 ∨ c.hc N 2 = 1 := by
    fin_cases i <;> simp at hlt <;> omega
  have b0 : c.hc N 0 ≤ 2 := by omega
  have b1 : c.hc N 1 ≤ 2 := by omega
  have b2 : c.hc N 2 ≤ 2 := by omega
  have hi0' : (3 : ℤ) ≤ (c.Fs N i0).card := by exact_mod_cast hi0
  fin_cases i0 <;> simp at m hi0' <;>
    rcases hone with h | h | h <;>
    interval_cases (c.hc N 0) <;> interval_cases (c.hc N 1) <;> interval_cases (c.hc N 2) <;> omega

/-- **HIGHGAP, negative `q`** (finite form, l.57–63). -/
theorem highgap_neg_core (hN : c.Cut N) (hsp : c.Sparse N) (hq : c.q < 0)
    (hpath : ∀ i, 0 ≤ c.eps N i) (hen : ∀ i, 0 ≤ c.ee i) (h3 : ∃ i0, 3 ≤ (c.Fs N i0).card)
    (hnc : ∀ i, ¬ c.Init N i → 1 ≤ c.eps N i)
    (hgap : ∀ i j, j ≠ i → c.Init N i → 2 ≤ c.hc N i → c.Init N j → c.Pp N j = 0 → 1 ≤ c.eps N i) :
    False := by
  have B := (neg_budget hN hsp hq hpath hen).2
  have P0 := Pp_nonneg (c := c) (N := N) 0; have P1 := Pp_nonneg (c := c) (N := N) 1
  have P2 := Pp_nonneg (c := c) (N := N) 2
  have p0 := hpath 0; have p1 := hpath 1; have p2 := hpath 2
  have rotE : ∀ X : Fin 3, c.eps N X + c.eps N (X + 1) + c.eps N (X + 2) = c.eps N 0 + c.eps N 1 + c.eps N 2 :=
    fun X => sum3 _ _ _ _ (distinct3 X).1 (distinct3 X).2.1 (distinct3 X).2.2
  have rotP : ∀ X : Fin 3, c.Pp N X + c.Pp N (X + 1) + c.Pp N (X + 2) = c.Pp N 0 + c.Pp N 1 + c.Pp N 2 :=
    fun X => sum3 _ _ _ _ (distinct3 X).1 (distinct3 X).2.1 (distinct3 X).2.2
  have key : ∀ X, c.Init N X → 1 ≤ c.eps N X := by
    intro X hX
    have hX2 := neg_tips_two hN hsp hq hpath hen h3 X
    have rE := rotE X; have rP := rotP X
    have q1 := hpath (X + 1); have q2 := hpath (X + 2); have q0 := hpath X
    have r1 := Pp_nonneg (c := c) (N := N) (X + 1); have r2 := Pp_nonneg (c := c) (N := N) (X + 2)
    have r0 := Pp_nonneg (c := c) (N := N) X
    by_cases h1 : c.Init N (X + 1)
    · by_cases hp1 : c.Pp N (X + 1) = 0
      · exact hgap X (X + 1) (fin3_ne1 X) hX hX2 h1 hp1
      · by_cases h2 : c.Init N (X + 2)
        · exact hgap X (X + 2) (fin3_ne2 X) hX hX2 h2 (by omega)
        · have := hnc _ h2; omega
    · have e1 := hnc _ h1
      by_cases h2 : c.Init N (X + 2)
      · exact hgap X (X + 2) (fin3_ne2 X) hX hX2 h2 (by omega)
      · have := hnc _ h2; omega
  have k : ∀ X, 1 ≤ c.eps N X := fun X => by
    by_cases h : c.Init N X
    · exact key X h
    · exact hnc X h
  have := k 0; have := k 1; omega

end LiftCfg

end BridgePlan.HalfA

-- ===== GapTwo =====

/-!
# Two runs below points of a side give `ε ≥ 1` (HIGHGAP l.63, finite form)

If `H_i = [0, h − 1]` and a side `j ≠ i` has two points `y₀ < y₁` each preceded by `h − 1` missing
positions inside `I_j`, the `2(h − 1)` missing positions are uncovered in the reflection test of `d_i`,
so `d_i ≥ 2h − 2` and `ε_i = d_i − h + 1 ≥ h − 1`.
-/

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

theorem avoid_pair (i j k : Fin 3) (hjk : (j = i + 1 ∧ k = i + 2) ∨ (j = i + 2 ∧ k = i + 1))
    {x y z : ℤ} (hx : x ∈ c.S i) (hy : y ∈ c.S j) (hz : z ∈ c.S k) : x + y + z - c.q ≠ p := by
  intro h
  rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact c.avoid' i hx hy hz ⟨1, by omega⟩
  · exact c.avoid' i hx hz hy ⟨1, by omega⟩

theorem gap_two (hN : c.Cut N) (i j k : Fin 3) (hjk : (j = i + 1 ∧ k = i + 2) ∨ (j = i + 2 ∧ k = i + 1))
    (hI : c.Init N i) (y₀ y₁ : ℤ) (h0 : y₀ ∈ c.S j) (h1 : y₁ ∈ c.S j) (h01 : y₀ < y₁)
    (hrun : ∀ y ∈ ({y₀, y₁} : Finset ℤ), ∀ s, 1 ≤ s → s ≤ c.hc N i - 1 →
      y - s ∉ c.S j ∧ y - s ∈ c.Imid N j) :
    2 * (c.hc N i - 1) ≤ c.dd N i := by
  classical
  have hq' : c.q' = c.L i + c.L j + c.L k - p - c.q := by
    unfold q' P; rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;> simp <;> ring
  have hmj : c.m j = c.q' - c.L j := rfl
  have hmk : c.m k = c.q' - c.L k := rfl
  have hQ := hN.hQ
  set h := c.hc N i
  have hcardI : ∀ l : Fin 3, ((c.Imid N l).card : ℤ) = c.q' - 2 * N - 1 := by
    intro l; unfold Imid m; rw [Int.card_Icc]; omega
  have hdd : c.dd N i = (c.Imid N j).card - ((c.S j).filter (· ∈ c.Imid N j)).card -
      ((c.S k).filter (· ∈ c.Imid N k)).card := by
    unfold dd; rw [hcardI (i + 1), hcardI j]
    rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  set Y1 := (c.S j).filter (· ∈ c.Imid N j)
  set Z1 := ((c.S k).filter (· ∈ c.Imid N k)).image (fun z => p + c.q - c.L i - z)
  set U := Ico (y₀ - (h - 1)) y₀ ∪ Ico (y₁ - (h - 1)) y₁
  have hrun' : ∀ x ∈ U, ∃ y ∈ ({y₀, y₁} : Finset ℤ), ∃ s, 1 ≤ s ∧ s ≤ h - 1 ∧ x = y - s := by
    intro x hx
    rcases mem_union.1 hx with hx | hx <;> rw [mem_Ico] at hx
    · exact ⟨y₀, by simp, y₀ - x, by omega, by omega, by ring⟩
    · exact ⟨y₁, by simp, y₁ - x, by omega, by omega, by ring⟩
  have hZ1 : Z1.card = ((c.S k).filter (· ∈ c.Imid N k)).card :=
    card_image_of_injective _ (fun a b h => by simpa using h)
  have hh := hc_pos hN i
  have hU : (U.card : ℤ) = 2 * (h - 1) := by
    have hdisj : Disjoint (Ico (y₀ - (h - 1)) y₀) (Ico (y₁ - (h - 1)) y₁) := by
      rw [disjoint_left]; intro x hx hx'
      rw [mem_Ico] at hx hx'
      -- `y₀` is not in the run below `y₁`
      by_cases hy : y₁ - (h - 1) ≤ y₀
      · have := (hrun y₁ (by simp) (y₁ - y₀) (by omega) (by omega)).1
        rw [show y₁ - (y₁ - y₀) = y₀ by ring] at this; exact this h0
      · omega
    rw [card_union_of_disjoint hdisj, Int.card_Ico, Int.card_Ico]; push_cast; omega
  have hsub : Y1 ∪ Z1 ∪ U ⊆ c.Imid N j := by
    intro x hx
    simp only [Y1, Z1, mem_union, mem_filter, mem_image] at hx
    rcases hx with (⟨_, h⟩ | ⟨z, ⟨_, hz⟩, rfl⟩) | hU'
    · exact h
    · simp only [Imid, mem_Icc] at hz ⊢
      rw [hmj]; rw [hmk] at hz; constructor <;> omega
    · obtain ⟨y, hy, s, hs1, hs2, rfl⟩ := hrun' x hU'
      exact (hrun y hy s hs1 hs2).2
  have d1 : Disjoint Y1 Z1 := by
    rw [disjoint_left]; intro x hx hx'
    simp only [Y1, Z1, mem_filter, mem_image] at hx hx'
    obtain ⟨z, ⟨hz, _⟩, rfl⟩ := hx'
    exact avoid_pair i j k hjk (c.L_mem i) hx.1 hz (by ring)
  have d2 : Disjoint (Y1 ∪ Z1) U := by
    rw [disjoint_left]; intro x hx hxU
    obtain ⟨y, hy, s, hs1, hs2, rfl⟩ := hrun' x hxU
    rcases mem_union.1 hx with hx | hx
    · exact (hrun y hy s hs1 hs2).1 (mem_filter.1 hx).1
    · simp only [Z1, mem_image, mem_filter] at hx
      obtain ⟨z, ⟨hz, _⟩, hzx⟩ := hx
      have hs : s ∈ c.defic i 0 N := by rw [hI]; simp only [mem_Icc]; omega
      simp only [defic, mem_filter, mem_image] at hs
      obtain ⟨⟨w, hwS, hw⟩, -⟩ := hs
      have hyS : y ∈ c.S j := by
        simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl <;> assumption
      exact avoid_pair i j k hjk hwS hyS hz (by omega)
  have := card_le_card hsub
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1, hZ1] at this
  rw [hdd]; omega

/-- The gap count of HIGHGAP l.63: `ε_i ≥ 1` once `h_i ≥ 2`. -/
theorem eps_of_gap_two (hN : c.Cut N) (i j k : Fin 3) (hjk : (j = i + 1 ∧ k = i + 2) ∨ (j = i + 2 ∧ k = i + 1))
    (hI : c.Init N i) (h2 : 2 ≤ c.hc N i) (y₀ y₁ : ℤ) (h0 : y₀ ∈ c.S j) (h1 : y₁ ∈ c.S j) (h01 : y₀ < y₁)
    (hrun : ∀ y ∈ ({y₀, y₁} : Finset ℤ), ∀ s, 1 ≤ s → s ≤ c.hc N i - 1 →
      y - s ∉ c.S j ∧ y - s ∈ c.Imid N j) :
    1 ≤ c.eps N i := by
  have := gap_two hN i j k hjk hI y₀ y₁ h0 h1 h01 hrun
  unfold eps; omega

end LiftCfg

end BridgePlan.HalfA
