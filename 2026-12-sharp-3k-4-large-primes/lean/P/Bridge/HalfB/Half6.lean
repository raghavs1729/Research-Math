import P.Bridge.HalfB.Half5

/-!
# Block `HalfB`: the half turn, Shapes I and II (the cases where `A` meets a set)

w8b-s5.tex, proof of Proposition w8-S5. Labels `α_a ≥ α_b ≥ α_c`, after Proposition w8b-tail.
Meeting relations in deficits: `MXY` (`X` meets `Y`) is `m_Z < t_Y`; `a` is clipped iff it meets
`c`, `b` iff it meets `c`, `c` iff it meets `b`. Proposition w8b-contained and Lemma w8b-oneclip say
that at least two of these three hold (`two_clipped`).
* `final_ap`: two sets `X, Y` with `g_X, g_Y ≤ 0`, counts `h, h, h + 1`, partners meeting each other:
  three progressions (Lemma w8b-pair (c), Lemma w8b-tips).
* `shapeI`: Shape I (`α_a = α_b = q̂ > α_c`, `a = 0`).
* `shapeII_meets`: Shape II (`α_a > q̂ = α_b = α_c`, `a = a_a = 1`) when `A` meets both.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity Local Config APz

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {K : Config p} {N : ℤ}

namespace S5

variable (hS : S5 K N)
include hS

/-- Proposition w8b-contained and Lemma w8b-oneclip: at least two sets are clipped. -/
theorem two_clipped (hI : IntegerLemma) {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : K.aa N b ≤ K.aa N a) (h2 : K.aa N c ≤ K.aa N b) (hy0 : 0 ≤ K.aa N b) :
    (K.m b < K.t N c ∧ K.m a < K.t N c) ∨ (K.m b < K.t N c ∧ K.m a < K.t N b) ∨
      (K.m a < K.t N c ∧ K.m a < K.t N b) := by
  have ea := K.aa_eq N hab hbc hac
  have eb := K.aa_eq N hab.symm hac hbc
  have n1 := hS.tm_ne hac hbc.symm hab   -- t_c ≠ m_b
  have n2 := hS.tm_ne hbc hac.symm hab.symm  -- t_c ≠ m_a
  have n3 := hS.tm_ne hbc.symm hab.symm hac.symm  -- t_b ≠ m_a
  by_contra hno
  push Not at hno
  obtain ⟨c1, c2, c3⟩ := hno
  by_cases MAC : K.m b < K.t N c
  · by_cases MBC : K.m a < K.t N c
    · exact absurd (c1 MAC) (by omega)
    · by_cases MCB : K.m a < K.t N b
      · exact absurd (c2 MAC) (by omega)
      · have g1 : K.t N a < K.aa N b := by omega
        have g2 : K.aa N a ≤ K.t N b := by omega
        have g3 : K.aa N a ≤ K.t N c := by omega
        exact hS.oneclip_a hab hbc hac h1 h2 hy0 g1 g2 g3
  · by_cases MBC : K.m a < K.t N c
    · by_cases MCB : K.m a < K.t N b
      · exact absurd (c3 MBC) (by omega)
      · exact hS.oneclip_b hab hbc hac h1 h2 hy0 (by omega) (by omega) (by omega)
    · by_cases MCB : K.m a < K.t N b
      · exact hS.oneclip_c hab hbc hac h1 h2 hy0 (by omega) (by omega) (by omega)
      · exact hS.contained hI hab hbc hac h1 h2 (by omega) (by omega) (by omega)

/-- Counts `h, h, h + 1` with `g_X, g_Y ≤ 0` and the partners of `X` and of `Y` meeting each other. -/
theorem final_ap {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z)
    (mXY : K.m X < K.t N Y) (mXZ : K.m X < K.t N Z) (mYX : K.m Y < K.t N X) (mYZ : K.m Y < K.t N Z)
    (gX : 3 * K.h N X - (K.h N X + K.h N Y + K.h N Z) + 1 - K.sg X - (K.Ap N - K.Pp N X) - K.e X -
      K.d N Y - K.d N Z ≤ 0)
    (gY : 3 * K.h N Y - (K.h N X + K.h N Y + K.h N Z) + 1 - K.sg Y - (K.Ap N - K.Pp N Y) - K.e Y -
      K.d N X - K.d N Z ≤ 0)
    (hh : K.h N X = K.h N Y) (hZ : K.h N Z = K.h N X + 1) : False := by
  have hU : K.U N = K.h N X + K.h N Y + K.h N Z := by
    have := sum3 (fun i => K.h N i) hXY hYZ hXZ; simp only [U]; linarith
  obtain ⟨a1, a2, a3, a4⟩ := hS.pair_nums hXY hYZ hXZ mXY mXZ
  obtain ⟨b1, b2, b3, b4⟩ := hS.pair_nums hXY.symm hXZ hYZ mYX mYZ
  rw [hU] at a4 b4
  have hcard : ∀ {V W : Fin 3}, K.h N V ≠ K.h N W → K.H N V ≠ K.H N W := fun h e => h (by
    simp only [Config.h]; rw [e])
  rcases hS.outcome hXY hYZ hXZ mXY mXZ (by linarith) (by linarith) with
    ⟨g, hg, hY1, hZ1⟩ | ⟨e, -, -⟩
  · rcases hS.outcome hXY.symm hXZ hYZ mYX mYZ (by linarith) (by linarith) with
      ⟨g', hg', hX2, hZ2⟩ | ⟨e, -, -⟩
    · exact hS.np_two hYZ hXZ.symm hXY.symm hg hg' hY1 hZ1 hZ2 hX2
    · exact hcard (by omega) e
  · exact hcard (by omega) e

/-- **Shape I**: `α_a = α_b = q̂ > α_c`, `a = 0`, `e = 0`. -/
theorem shapeI (hI : IntegerLemma) {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hxa : K.aa N a = K.q + 1) (hyb : K.aa N b = K.q + 1) (hzc : K.aa N c < K.q + 1)
    (hA0 : K.Ap N = 0) (he : esum (K := K) = 0) : False := by
  have hq := hS.q2
  have e0 : ∀ l, K.e l = 0 := by
    have := hS.e0 0; have := hS.e0 1; have := hS.e0 2
    simp only [esum] at he
    intro l; fin_cases l <;> simp <;> omega
  have Pz : ∀ l, K.Pp N l = 0 := by
    have := Pp_nonneg (K := K) N 0; have := Pp_nonneg (K := K) N 1; have := Pp_nonneg (K := K) N 2
    simp only [Ap] at hA0
    intro l; fin_cases l <;> simp <;> omega
  have ea := K.aa_eq N hab hbc hac
  have eb := K.aa_eq N hab.symm hac hbc
  have ec := K.aa_eq N hac.symm hab hbc.symm
  -- `t ≠ m` for the six relations
  have nAB := hS.tm_ne hab hbc hac          -- t_b ≠ m_c
  have nAC := hS.tm_ne hac hbc.symm hab      -- t_c ≠ m_b
  have nBA := hS.tm_ne hab.symm hac hbc      -- t_a ≠ m_c
  have nBC := hS.tm_ne hbc hac.symm hab.symm -- t_c ≠ m_a
  have nCA := hS.tm_ne hac.symm hab hbc.symm -- t_a ≠ m_b
  have nCB := hS.tm_ne hbc.symm hab.symm hac.symm  -- t_b ≠ m_a
  have nn : ∀ V : Fin 3, 0 ≤ K.sg V ∧ 0 ≤ K.d N V := fun V => ⟨sg_nonneg hS.hc V, d_nonneg N V⟩
  have := nn a; have := nn b; have := nn c
  have h2c := hS.two_clipped hI hab hbc hac (by omega) (by omega) (by omega)
  by_cases MCB : K.m a < K.t N b
  · have MCA : K.m b < K.t N a := by omega
    by_cases MAC : K.m b < K.t N c
    · by_cases MBC : K.m a < K.t N c
      · -- final case
        have pa := hS.pairc hab hbc hac MCB MBC
        have pb := hS.pairc hab.symm hac hbc MCA MAC
        have ma := hS.meet_each hac hbc.symm hab MAC MCA
        have mb := hS.meet_each hbc hac.symm hab.symm MBC MCB
        simp only [Pz, hA0, e0] at pa pb
        by_cases MAB : K.m c < K.t N b <;> by_cases MBA : K.m c < K.t N a
        · exact hS.six he (fun V W hVW => by
            rcases fin3_cases hab hbc hac V with rfl | rfl | rfl <;>
            rcases fin3_cases hab hbc hac W with rfl | rfl | rfl <;> first | exact absurd rfl hVW |
              assumption)
        · have pbc := hS.pairb hac.symm hab hbc.symm MAB (by omega)
          have mba := hS.meet_b hab hbc hac MAB
          rw [if_pos (by omega)] at mba
          simp only [Pz, hA0, e0] at pbc
          exact hS.final_ap hab hbc hac MCB MBC MCA MAC (by simp only [Pz, hA0, e0]; omega)
            (by simp only [Pz, hA0, e0]; omega) (by omega) (by omega)
        · have pbc := hS.pairb hbc.symm hab.symm hac.symm MBA (by omega)
          have mba := hS.meet_b hab.symm hac hbc MBA
          rw [if_pos (by omega)] at mba
          simp only [Pz, hA0, e0] at pbc
          exact hS.final_ap hab hbc hac MCB MBC MCA MAC (by simp only [Pz, hA0, e0]; omega)
            (by simp only [Pz, hA0, e0]; omega) (by omega) (by omega)
        · have pc := hS.paira hac.symm hab hbc.symm (by omega) (by omega)
          simp only [Pz, hA0, e0] at pc
          exact hS.final_ap hab hbc hac MCB MBC MCA MAC (by simp only [Pz, hA0, e0]; omega)
            (by simp only [Pz, hA0, e0]; omega) (by omega) (by omega)
      · -- `B` meets nobody; `A` meets `C`
        have mac := hS.meet_each hac hbc.symm hab MAC MCA
        have pa := hS.pairb hac hbc.symm hab MCB (by omega)
        have mcb := hS.meet_b hbc.symm hab.symm hac.symm MCB
        rw [if_neg (by omega)] at mcb
        simp only [Pz, hA0, e0] at pa
        by_cases MAB : K.m c < K.t N b
        · have pc := hS.pairb hac.symm hab hbc.symm MAB (by omega)
          have mab := hS.meet_b hab hbc hac MAB
          rw [if_pos (by omega)] at mab
          simp only [Pz, hA0, e0] at pc
          linarith
        · have pc := hS.paira hac.symm hab hbc.symm (by omega) (by omega)
          simp only [Pz, hA0, e0] at pc
          linarith
    · -- `A` meets nobody; `B` meets `C`
      have MBC : K.m a < K.t N c := by omega
      have mbc := hS.meet_each hbc hac.symm hab.symm MBC MCB
      have pb := hS.pairb hbc hac.symm hab.symm MCA (by omega)
      have mca := hS.meet_b hac.symm hab hbc.symm MCA
      rw [if_neg (by omega)] at mca
      simp only [Pz, hA0, e0] at pb
      by_cases MBA : K.m c < K.t N a
      · have pc := hS.pairb hbc.symm hab.symm hac.symm MBA (by omega)
        have mba := hS.meet_b hab.symm hac hbc MBA
        rw [if_pos (by omega)] at mba
        simp only [Pz, hA0, e0] at pc
        linarith
      · have pc := hS.paira hac.symm hab hbc.symm (by omega) (by omega)
        simp only [Pz, hA0, e0] at pc
        linarith
  · -- `C` meets neither: `A, B` meet `C`
    have MAC : K.m b < K.t N c := by omega
    have MBC : K.m a < K.t N c := by omega
    have pa := hS.pairb hab hbc hac MBC (by omega)
    have pb := hS.pairb hab.symm hac hbc MAC (by omega)
    have mb := hS.meet_b hbc hac.symm hab.symm MBC
    have ma := hS.meet_b hac hbc.symm hab MAC
    rw [if_neg (by omega)] at mb ma
    simp only [Pz, hA0, e0] at pa pb
    have hha : K.h N a = K.P N b := by linarith
    have hhb : K.h N b = K.P N a := by linarith
    exact hS.shapeI_ident hab hbc hac hxa hyb hA0 he MAC MBC (by linarith) (by linarith)
      (by linarith) (by linarith) hha hhb

end S5

end BridgePlan.HalfB
