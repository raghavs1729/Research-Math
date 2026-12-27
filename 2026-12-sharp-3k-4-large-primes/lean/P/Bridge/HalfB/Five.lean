import P.Bridge.HalfB.NoShort
import P.Bridge.HalfB.Seam6
import P.Bridge.HalfB.Seam7

/-!
# Block `HalfB`: Stage 5, basic facts (paper w8b-s5.tex, Lemma w8b-five (a)–(d), (g))

Setting of Stage 5: exact cut, `q ≥ 2`, every set long. Notation: `q̂ = q + 1`, `Σ = σ_A + σ_B + σ_C`,
`a_X = P⁺_X` (`Pp`), `a = A⁺` (`Ap`); the seam quantities `α = aa`, `ψ = ss`, `ω = cc` (SeamCount.lean),
`e = e_A + e_B + e_C`; for an integer `b`, `u_X(b) = |H_X ∩ (t_X − b, ∞)|` (the paper's
`|T_X ∩ [0, b − 1]|` with `T_X = t_X − H_X`).

* (a) `five_a`: `2 P_X = q̂ + Σ − 2σ_X + 2a_X`.
* (b) `five_b`: `α_X = U − 3h_X − q̂ − 1 + e_X + ΣP + P_X + ψ_Y + ψ_Z`, and
  `Σα − 2Σψ = Λ = 3q̂ − 3 + 2Σ + 4a + e` (`five_b_sum`).
* (c) `five_c`: for a long `Y`, `4h_Y ≥ 2 + q̂ + Σ + 2a + 2(e_Y + d_X + d_Z) + 2θ_Y`; `two_le_h_of_long`.
* (d) `five_d`: no two `θ` vanish (with no common-step tips).
* (g) `five_g`: if `max(0, α_Y, α_Z) ≤ b ≤ t_X` then `ψ_X ≥ b − 2u_X(b)` (contact + seam paths).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity Config

namespace Config

variable {p : ℕ} {K : Config p}

def Sg : ℤ := K.sg 0 + K.sg 1 + K.sg 2
def esum : ℤ := K.e 0 + K.e 1 + K.e 2
/-- `u_X(b) = |H_X ∩ (t_X − b, ∞)|`. -/
def uu (n : ℤ) (i : Fin 3) (b : ℤ) : ℤ := ((K.H n i).filter (fun w => K.t n i - b < w)).card

theorem s_sum {i : Fin 3} : 2 * K.s i = 3 * (K.q + 1) - K.Sg - 2 * (K.q + 1) + 2 * K.sg i := by
  fin_cases i <;> simp only [Sg, sg, j3, k3, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.reduceAdd] <;> ring

/-- **Lemma w8b-five (a).** -/
theorem five_a {n : ℤ} (hc : K.CutHyp n) (i : Fin 3) :
    2 * K.P n i = (K.q + 1) + K.Sg - 2 * K.sg i + 2 * K.Pp n i := by
  have := P_split hc i; have := s_sum (K := K) (i := i); linarith

theorem Ptot_eq {n : ℤ} (hc : K.CutHyp n) :
    2 * K.Ptot n = 3 * (K.q + 1) + K.Sg + 2 * K.Ap n := by
  have a0 := five_a hc 0; have a1 := five_a hc 1; have a2 := five_a hc 2
  simp only [Ptot, Ap, Sg] at *; linarith

/-- **Lemma w8b-five (b).** -/
theorem five_b {n : ℤ} (hc : K.CutHyp n) (i : Fin 3) :
    K.aa n i = K.U n - 3 * K.h n i - (K.q + 1) - 1 + K.e i + K.Ptot n + K.P n i +
      K.ss n (j3 i) + K.ss n (k3 i) := by
  have := K.a_identity hc.window i; linarith

theorem five_b_sum {n : ℤ} (hc : K.CutHyp n) :
    (K.aa n 0 + K.aa n 1 + K.aa n 2) - 2 * (K.ss n 0 + K.ss n 1 + K.ss n 2) =
      3 * (K.q + 1) - 3 + 2 * K.Sg + 4 * K.Ap n + K.esum := by
  have := (K.sum_identity hc.window).1
  have := Ptot_eq hc
  simp only [esum] at *
  linarith

/-- **Lemma w8b-five (c)**, for a long set `Y = i`. -/
theorem five_c {n : ℤ} (hc : K.CutHyp n) (i : Fin 3) (hl : K.q < K.D i) :
    2 + (K.q + 1) + K.Sg + 2 * K.Ap n + 2 * K.beta n i + 2 * K.th n i ≤ 4 * K.h n i := by
  have l := longF hc i hl
  have d := D_identity hc i
  have hU := U_eq (K := K) n i
  have g1 : K.sg (j3 i) = K.q + 1 - K.s (j3 (j3 i)) - K.s (k3 (j3 i)) := rfl
  have g2 : K.sg (k3 i) = K.q + 1 - K.s (j3 (k3 i)) - K.s (k3 (k3 i)) := rfl
  rw [j3_k3, k3_j3] at g1
  rw [j3_k3', k3_k3] at g2
  have hS : K.Sg = K.sg i + K.sg (j3 i) + K.sg (k3 i) := by
    fin_cases i <;> simp [Sg, j3, k3] <;> ring
  have g0 : K.sg i = K.q + 1 - K.s (j3 i) - K.s (k3 i) := rfl
  have hP := Pp_nonneg (K := K) n i
  have hA : K.Ap n = K.Pp n i + K.Pp n (j3 i) + K.Pp n (k3 i) := by
    fin_cases i <;> simp [Ap, j3, k3] <;> ring
  have := Pp_nonneg (K := K) n (j3 i); have := Pp_nonneg (K := K) n (k3 i)
  linarith

theorem two_le_h_of_long {n : ℤ} (hc : K.CutHyp n) (hq2 : 2 ≤ K.q) (hall : ∀ l, K.q < K.D l)
    (he : ∀ l, 0 ≤ K.e l) (i : Fin 3) : 2 ≤ K.h n i := by
  have := five_c hc i (hall i)
  have := sg_nonneg hc 0; have := sg_nonneg hc 1; have := sg_nonneg hc 2
  have := Pp_nonneg (K := K) n 0; have := Pp_nonneg (K := K) n 1; have := Pp_nonneg (K := K) n 2
  have : 0 ≤ K.th n i := th_nonneg hc.n_nn i
  have hb : 0 ≤ K.beta n i := by
    simp only [beta]
    have := d_nonneg (K := K) n (j3 i); have := d_nonneg (K := K) n (k3 i); have := he i
    omega
  simp only [Sg, Ap] at *
  omega

/-- **Lemma w8b-five (d)**: no two `θ` vanish. -/
theorem five_d {n : ℤ} (hc : K.CutHyp n) (hq2 : 2 ≤ K.q) (hall : ∀ l, K.q < K.D l)
    (he : ∀ l, 0 ≤ K.e l) (hnp : ∀ g ≥ 1, ¬ CommonProg K n g) (i : Fin 3) :
    ¬ (K.th n i = 0 ∧ K.th n (j3 i) = 0) := by
  rintro ⟨h1, h2⟩
  obtain ⟨g, hg, hp⟩ := commonProg_of_theta hc.n_nn i h1 h2 (two_le_h_of_long hc hq2 hall he)
  exact hnp g hg hp

theorem t_mem {n : ℤ} (hn : 0 ≤ n) (i : Fin 3) : K.t n i ∈ K.H n i := by
  unfold t
  obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_eq_sup' (Finset.insert_nonempty 0 (K.H n i)) id
  rw [hx']
  rcases mem_insert.1 hx with h | h
  · subst h; exact zero_mem_H hn i
  · exact h

theorem le_t {n : ℤ} {i : Fin 3} {v : ℤ} (hv : v ∈ K.H n i) : v ≤ K.t n i := by
  unfold t; exact Finset.le_sup' id (mem_insert_of_mem hv)

end Config

/-- The arithmetic of `five_g`: the core points of the contact are interior. -/
theorem five_g_arith (p N Lx Ly Lz y z tY tZ q : ℤ) (hN : 0 < N) (hNp : 16 * N ≤ p)
    (lx : 32 * Lx + N ≥ 16 * p) (ly : 32 * Ly + N ≥ 16 * p) (lz : 32 * Lz + N ≥ 16 * p)
    (ux : 32 * Lx ≤ 16 * p + N) (uy : 32 * Ly ≤ 16 * p + N) (uz : 32 * Lz ≤ 16 * p + N)
    (cy : 64 * y ≤ 16 * p + N) (cz : 64 * z ≤ 16 * p + N) (ty : 16 * tY ≤ N) (tz : 16 * tZ ≤ N)
    (hq0 : 0 ≤ q) (hqN : 16 * q ≤ N) (hmin : Ly - tY ≤ y + z ∨ Lz - tZ ≤ y + z) :
    N + 1 ≤ Ly - y ∧ Ly - y ≤ (Lx + Ly + Lz - p - q) - N - 1 ∧
      N + 1 ≤ Lz - z ∧ Lz - z ≤ (Lx + Ly + Lz - p - q) - N - 1 := by
  rcases hmin with h | h <;> refine ⟨by omega, by omega, by omega, by omega⟩

variable {p : ℕ} [Fact p.Prime]

/-- **Lemma w8b-five (g)**: if `max(0, α_Y, α_Z) ≤ b ≤ t_X`, then `ψ_X ≥ b − 2 u_X(b)`. -/
theorem five_g [PlanHyps] {A B C : Finset (ZMod p)} (h : Extremal A B C) (hr : 1 ≤ trioR A B C)
    (c : HalfAI.LiftCfg p) (hl : c.IsLiftOf (side A B C)) {N : ℤ} (hf : CutFacts c N)
    (hqN : 16 * c.q ≤ N) (hq0 : 0 ≤ c.q) (i : Fin 3) (b : ℤ) (hb0 : 0 ≤ b)
    (hbY : c.toConfig.aa N (j3 i) ≤ b) (hbZ : c.toConfig.aa N (k3 i) ≤ b) (hbt : b ≤ c.toConfig.t N i) :
    b - 2 * c.toConfig.uu N i b ≤ c.toConfig.ss N i := by
  classical
  set K := c.toConfig with hK
  have hN := hf.N_pos
  have hn : 0 ≤ N := hN.le
  obtain ⟨y, hy, z, hz, hy0, hz0, hmin⟩ := seam6 h hr c hl hf (j3 i) (k3 i) (by fin_cases i <;> decide)
  -- high deficits are at most `N / 16`
  have hHN : ∀ j : Fin 3, ∀ v ∈ K.H N j, 16 * v ≤ N := by
    intro j v hv
    rw [Config.mem_H, Config.mem_dfc] at hv
    obtain ⟨⟨hs, hv0, -⟩, hvN⟩ := hv
    by_cases hh : Hi c N j (c.L j - v)
    · unfold Hi at hh; linarith
    · have := hf.core j (c.L j - v) hs hh; have := hf.L_lo j; have := hf.Np
      omega
  have tY := hHN _ _ (t_mem (K := K) hn (j3 i))
  have tZ := hHN _ _ (t_mem (K := K) hn (k3 i))
  have tY0 := H_nonneg (t_mem (K := K) hn (j3 i))
  have tZ0 := H_nonneg (t_mem (K := K) hn (k3 i))
  have hmin' : c.L (j3 i) - K.t N (j3 i) ≤ y + z ∨ c.L (k3 i) - K.t N (k3 i) ≤ y + z := by
    rcases le_total (c.L (j3 i) - K.t N (j3 i)) (c.L (k3 i) - K.t N (k3 i)) with e | e
    · left; rw [min_eq_left e] at hmin; exact hmin
    · right; rw [min_eq_right e] at hmin; exact hmin
  have hQs : K.Qs = c.L i + c.L (j3 i) + c.L (k3 i) - p - c.q := by
    simp only [Config.Qs, hK, HalfAI.LiftCfg.toConfig]
    fin_cases i <;> simp [j3, k3] <;> ring
  obtain ⟨a1, a2, a3, a4⟩ := five_g_arith p N (c.L i) (c.L (j3 i)) (c.L (k3 i)) y z _ _ c.q hN hf.Np
    (hf.L_lo i) (hf.L_lo _) (hf.L_lo _) (hf.L_hi i) (hf.L_hi _) (hf.L_hi _)
    (hf.core _ y hy hy0) (hf.core _ z hz hz0) tY tZ hq0 hqN hmin'
  rw [← hQs] at a2 a4
  have hyV : c.L (j3 i) - y ∈ K.V N (j3 i) := by
    have hb := c.sub _ y hy
    exact (mem_V_iff (K := K) hb.1 hb.2 (by simp only [Config.J, mem_Icc]; exact ⟨a1, a2⟩)).2 hy
  have hzV : c.L (k3 i) - z ∈ K.V N (k3 i) := by
    have hb := c.sub _ z hz
    exact (mem_V_iff (K := K) hb.1 hb.2 (by simp only [Config.J, mem_Icc]; exact ⟨a3, a4⟩)).2 hz
  have mu1 := min'_le _ _ hyV
  have mu2 := min'_le _ _ hzV
  -- `α` in terms of `m`
  have eY : K.aa N (j3 i) = K.t N (k3 i) + K.t N i + 1 - K.m (j3 i) := by
    simp only [aa, j3_k3, k3_j3]
  have eZ : K.aa N (k3 i) = K.t N i + K.t N (j3 i) + 1 - K.m (k3 i) := by
    simp only [aa, j3_k3', k3_k3]
  have mY : K.m (j3 i) = K.Qs - c.L (j3 i) := by
    have := K.L_sub_Qs (j3 i); have e : K.L (j3 i) = c.L (j3 i) := rfl; omega
  have mZ : K.m (k3 i) = K.Qs - c.L (k3 i) := by
    have := K.L_sub_Qs (k3 i); have e : K.L (k3 i) = c.L (k3 i) := rfl; omega
  have hv : (((K.t N i - b).toNat : ℕ) : ℤ) <
      K.Qs - (K.V N (j3 i)).min' ⟨_, hyV⟩ - (K.V N (k3 i)).min' ⟨_, hzV⟩ := by
    rw [Int.toNat_of_nonneg (by omega)]
    rcases hmin' with e | e <;> omega
  have main := K.seam7_config N hn i ⟨_, hyV⟩ ⟨_, hzV⟩ _ hv
  rw [Int.toNat_of_nonneg (by omega)] at main
  simp only [ss, uu]
  linarith

end BridgePlan.HalfB
