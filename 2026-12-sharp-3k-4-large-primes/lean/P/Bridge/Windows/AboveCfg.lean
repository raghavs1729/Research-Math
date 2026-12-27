import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Above four (4.1): abstract configurations

The proof of w5 `prop:above4grid` works with weak limits of the measures of `A = X₁`, `B = X₂`,
`S = A + B` in the coordinates `ι(a) = L (a m mod p)/p ∈ ℝ/Lℤ` of a multiplier `m`. We record these
limits by their **primitives** (cumulative mass functions) `A B S : ℝ → ℝ`: monotone, `1`-Lipschitz
(grid bound), with periodic increments `1, 1, 3` (units: a set of `k` residues has mass `k/(αp)`).
`As`, `Bs` are the Hausdorff limits `A_*`, `B_*` (as `L`-periodic subsets of `ℝ`).

`Cfg` collects exactly the properties used by the paper: (D1) domination, (D2) holes, (D3)
diameters, and "support ⊆ Hausdorff limit". Densities never appear: "`f = 0` on `(u,v)`" is
`A u = A v`, "`f = 1` on `(u,v)`" is `A v - A u = v - u`, a.e. inequalities between densities are
inequalities between increments over all subintervals.

Basic tools: `mono_of_local` (a function monotone near every point of a closed interval is monotone on
it), `InSupp` (points of the closed support), `eq_of_no_supp` and its finite form.
-/

open Set Metric

namespace BridgePlan.Above

/-! ### Local monotonicity and supports -/

/-- A function monotone on a neighbourhood (inside `[u,v]`) of every point of `[u,v]` is monotone on
`[u,v]`. -/
theorem mono_of_local {Ψ : ℝ → ℝ} {u v : ℝ}
    (h : ∀ x ∈ Icc u v, ∃ δ > 0, ∀ y z, y ∈ Icc u v → z ∈ Icc u v → y ≤ z → x - δ < y →
      z < x + δ → Ψ y ≤ Ψ z) : MonotoneOn Ψ (Icc u v) := by
  choose! δ hδ hδm using h
  obtain ⟨η, hη, hleb⟩ := lebesgue_number_lemma_of_metric (s := Icc u v) (ι := Icc u v)
    (c := fun i => ball (i : ℝ) (δ i)) isCompact_Icc (fun i => isOpen_ball)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hδ x hx)⟩)
  -- monotone on short intervals
  have short : ∀ y z, y ∈ Icc u v → z ∈ Icc u v → y ≤ z → z - y < η → Ψ y ≤ Ψ z := by
    intro y z hy hz hyz hzy
    obtain ⟨i, hi⟩ := hleb y hy
    have h1 : y ∈ ball (i : ℝ) (δ i) := hi (mem_ball_self hη)
    have h2 : z ∈ ball (i : ℝ) (δ i) := hi (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [mem_ball, Real.dist_eq, abs_lt] at h1 h2
    exact hδm i i.2 y z hy hz hyz (by linarith) (by linarith)
  intro y hy z hz hyz
  obtain ⟨N, hN⟩ := exists_nat_gt ((z - y) / η)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (by linarith) hη.le) hN
  have hstep : (z - y) / N < η := by
    rw [div_lt_iff₀ hN0]; rw [div_lt_iff₀ hη] at hN; linarith
  set w : ℕ → ℝ := fun j => y + (z - y) * j / N
  have hw : ∀ j ≤ N, w j ∈ Icc u v := by
    intro j hj
    have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj
    have h0 : 0 ≤ (z - y) * j / N := div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hN0.le
    have h1 : (z - y) * j / N ≤ z - y := by
      rw [div_le_iff₀ hN0]; nlinarith
    exact ⟨by simp only [w]; linarith [hy.1], by simp only [w]; linarith [hz.2]⟩
  have key : ∀ j ≤ N, Ψ y ≤ Ψ (w j) := by
    intro j
    induction j with
    | zero => intro _; simp [w]
    | succ j ih =>
      intro hj
      have := ih (Nat.le_of_succ_le hj)
      refine this.trans (short _ _ (hw j (Nat.le_of_succ_le hj)) (hw (j+1) hj) ?_ ?_)
      · simp only [w]; push_cast
        have : (z - y) * j / N ≤ (z - y) * (j + 1) / N :=
          div_le_div_of_nonneg_right (by nlinarith) hN0.le
        linarith
      · simp only [w]; push_cast
        have : y + (z - y) * (j + 1) / N - (y + (z - y) * j / N) = (z - y) / N := by ring
        linarith
  have := key N le_rfl
  simpa [w, mul_div_assoc, div_self hN0.ne'] using this

/-- `x` is in the closed support of the measure with primitive `Ψ`. -/
def InSupp (Ψ : ℝ → ℝ) (x : ℝ) : Prop := ∀ ε > 0, Ψ (x - ε) < Ψ (x + ε)

/-- A monotone continuous primitive with no support point in `(u,v)` is constant on `[u,v]`. -/
theorem eq_of_no_supp {Ψ : ℝ → ℝ} (hm : Monotone Ψ) (hc : Continuous Ψ) {u v : ℝ} (huv : u ≤ v)
    (h : ∀ x ∈ Ioo u v, ¬ InSupp Ψ x) : Ψ u = Ψ v := by
  rcases huv.lt_or_eq with huv | rfl
  swap; · rfl
  -- on every `[u', v'] ⊂ (u, v)` the function is antitone, hence constant
  have inner : ∀ u' v', u < u' → u' ≤ v' → v' < v → Ψ v' ≤ Ψ u' := by
    intro u' v' hu' huv' hv'
    have : MonotoneOn (fun t => -Ψ t) (Icc u' v') := by
      apply mono_of_local
      intro x hx
      have hx' : x ∈ Ioo u v := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have := h x hx'
      simp only [InSupp, not_forall, not_lt] at this
      obtain ⟨ε, hε, hle⟩ := this
      refine ⟨ε, hε, fun y z _ _ hyz hy hz => ?_⟩
      have := hm (show x - ε ≤ y by linarith); have := hm hyz; have := hm (show z ≤ x + ε by linarith)
      linarith
    have := this ⟨le_rfl, huv'⟩ ⟨huv', le_rfl⟩ huv'
    simp only at this; linarith
  apply le_antisymm (hm huv.le)
  -- `Ψ v ≤ Ψ u` by continuity
  have hmid : u < (u + v) / 2 ∧ (u + v) / 2 < v := ⟨by linarith, by linarith⟩
  have hε : Filter.Tendsto (fun n : ℕ => (v - u) / 2 * (1 / ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul ((v - u) / 2)
  have h1 : Filter.Tendsto (fun n : ℕ => Ψ (v - (v - u) / 2 * (1 / ((n : ℝ) + 1)))) Filter.atTop
      (nhds (Ψ v)) :=
    (hc.tendsto v).comp (by simpa using (tendsto_const_nhds (x := v)).sub hε)
  have h2 : Filter.Tendsto (fun n : ℕ => Ψ (u + (v - u) / 2 * (1 / ((n : ℝ) + 1)))) Filter.atTop
      (nhds (Ψ u)) :=
    (hc.tendsto u).comp (by simpa using (tendsto_const_nhds (x := u)).add hε)
  apply le_of_tendsto_of_tendsto h1 h2
  filter_upwards with n
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hq1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn
  have hq0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have : (v - u) / 2 * (1 / ((n : ℝ) + 1)) ≤ (v - u) / 2 := by nlinarith
  have : 0 < (v - u) / 2 * (1 / ((n : ℝ) + 1)) := by nlinarith
  exact inner _ _ (by linarith) (by linarith) (by linarith)

/-- Finite form: if the support points in `(u,v)` lie in a finite set, the primitive is constant. -/
theorem eq_of_supp_finite {Ψ : ℝ → ℝ} (hm : Monotone Ψ) (hc : Continuous Ψ) (t : Finset ℝ) :
    ∀ {u v : ℝ}, u ≤ v → (∀ x ∈ Ioo u v, InSupp Ψ x → x ∈ t) → Ψ u = Ψ v := by
  classical
  induction t using Finset.strongInduction with
  | H t ih =>
    intro u v huv h
    by_cases hex : ∃ p ∈ t, p ∈ Ioo u v
    · obtain ⟨p, hpt, hp⟩ := hex
      have e1 := ih (t.erase p) (Finset.erase_ssubset hpt) (u := u) (v := p) hp.1.le (by
        intro x hx hs
        exact Finset.mem_erase.2 ⟨(ne_of_lt hx.2), h x ⟨hx.1, hx.2.trans hp.2⟩ hs⟩)
      have e2 := ih (t.erase p) (Finset.erase_ssubset hpt) (u := p) (v := v) hp.2.le (by
        intro x hx hs
        exact Finset.mem_erase.2 ⟨(ne_of_gt hx.1), h x ⟨hp.1.trans hx.1, hx.2⟩ hs⟩)
      rw [e1, e2]
    · push Not at hex
      exact eq_of_no_supp hm hc huv fun x hx hs => hex x (h x hx hs) hx

/-- Positive mass on `[u,v]` gives a support point in `(u,v)`. -/
theorem exists_supp_of_lt {Ψ : ℝ → ℝ} (hm : Monotone Ψ) (hc : Continuous Ψ) {u v : ℝ}
    (huv : u ≤ v) (hlt : Ψ u < Ψ v) : ∃ x ∈ Ioo u v, InSupp Ψ x := by
  by_contra hne
  push Not at hne
  exact hlt.ne (eq_of_no_supp hm hc huv hne)

/-- Positive mass on `[u,v]` gives two distinct support points in `(u,v)`. -/
theorem exists_two_supp_of_lt {Ψ : ℝ → ℝ} (hm : Monotone Ψ) (hc : Continuous Ψ) {u v : ℝ}
    (huv : u ≤ v) (hlt : Ψ u < Ψ v) :
    ∃ x ∈ Ioo u v, ∃ y ∈ Ioo u v, x < y ∧ InSupp Ψ x ∧ InSupp Ψ y := by
  obtain ⟨x, hx, hsx⟩ := exists_supp_of_lt hm hc huv hlt
  by_contra hne
  push Not at hne
  apply hlt.ne
  apply eq_of_supp_finite hm hc {x} huv
  intro y hy hsy
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · exact absurd hsy (hne x hx y hy hxy hsx)
  · simp
  · exact absurd hsx (hne y hy x hx hxy hsy)

/-! ### Configurations -/

/-- **A configuration** (paper units: circle `ℝ/Lℤ`, a residue has mass `1/R`). -/
structure Cfg where
  L : ℝ
  hL : 4 < L
  A : ℝ → ℝ
  B : ℝ → ℝ
  S : ℝ → ℝ
  As : Set ℝ
  Bs : Set ℝ
  monoA : Monotone A
  monoB : Monotone B
  monoS : Monotone S
  lipA : ∀ x y, x ≤ y → A y - A x ≤ y - x
  lipB : ∀ x y, x ≤ y → B y - B x ≤ y - x
  lipS : ∀ x y, x ≤ y → S y - S x ≤ y - x
  perA : ∀ x, A (x + L) = A x + 1
  perB : ∀ x, B (x + L) = B x + 1
  perS : ∀ x, S (x + L) = S x + 3
  closedAs : IsClosed As
  closedBs : IsClosed Bs
  perAs : ∀ x (j : ℤ), x ∈ As → x + j * L ∈ As
  perBs : ∀ x (j : ℤ), x ∈ Bs → x + j * L ∈ Bs
  /-- `supp f_A ⊆ A_*`. -/
  suppA : ∀ x, InSupp A x → x ∈ As
  suppB : ∀ x, InSupp B x → x ∈ Bs
  /-- (D1) domination. -/
  domA : ∀ x ∈ As, ∀ u v, u ≤ v → B (v - x) - B (u - x) ≤ S v - S u
  domB : ∀ x ∈ Bs, ∀ u v, u ≤ v → A (v - x) - A (u - x) ≤ S v - S u
  /-- (D2) holes: `q` in the support of `(1 - s) dy`. -/
  hole : ∀ q, (∀ ε > 0, S (q + ε) - S (q - ε) < 2 * ε) → ∀ u v, u ≤ v → v ≤ u + L →
    (A v - A u) + (B (q - u) - B (q - v)) ≤ v - u
  /-- (D3) diameters. -/
  diam : ∀ k : ℕ, 1 ≤ k → ∀ c₁ ℓ₁ c₂ ℓ₂ : ℝ, 0 ≤ ℓ₁ → 0 ≤ ℓ₂ → ℓ₁ + ℓ₂ < L →
    (∀ x ∈ As, ∃ j : ℤ, c₁ ≤ k * x + j * L ∧ k * x + j * L ≤ c₁ + ℓ₁) →
    (∀ x ∈ Bs, ∃ j : ℤ, c₂ ≤ k * x + j * L ∧ k * x + j * L ≤ c₂ + ℓ₂) → False

namespace Cfg

variable (C : Cfg)

lemma contA : Continuous C.A := by
  refine Metric.continuous_iff.2 fun x ε hε => ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  rcases le_total x y with h | h
  · have := C.lipA x y h; have := C.monoA h
    rw [abs_lt] at hy ⊢; constructor <;> linarith
  · have := C.lipA y x h; have := C.monoA h
    rw [abs_lt] at hy ⊢; constructor <;> linarith

lemma contB : Continuous C.B := by
  refine Metric.continuous_iff.2 fun x ε hε => ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  rcases le_total x y with h | h
  · have := C.lipB x y h; have := C.monoB h
    rw [abs_lt] at hy ⊢; constructor <;> linarith
  · have := C.lipB y x h; have := C.monoB h
    rw [abs_lt] at hy ⊢; constructor <;> linarith

lemma contS : Continuous C.S := by
  refine Metric.continuous_iff.2 fun x ε hε => ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  rcases le_total x y with h | h
  · have := C.lipS x y h; have := C.monoS h
    rw [abs_lt] at hy ⊢; constructor <;> linarith
  · have := C.lipS y x h; have := C.monoS h
    rw [abs_lt] at hy ⊢; constructor <;> linarith

lemma hL0 : 0 < C.L := by linarith [C.hL]

/-- Holes, exchanged roles. -/
lemma hole' (q : ℝ) (hq : ∀ ε > 0, C.S (q + ε) - C.S (q - ε) < 2 * ε) (u v : ℝ) (huv : u ≤ v)
    (hvu : v ≤ u + C.L) : (C.B v - C.B u) + (C.A (q - u) - C.A (q - v)) ≤ v - u := by
  have := C.hole q hq (q - v) (q - u) (by linarith) (by linarith)
  simp only [sub_sub_cancel] at this
  linarith

/-- **Translation** of `A` by `tA` and `B` by `tB` (`S` by `tA + tB`). -/
def translate (tA tB : ℝ) : Cfg where
  L := C.L
  hL := C.hL
  A := fun x => C.A (x + tA)
  B := fun x => C.B (x + tB)
  S := fun x => C.S (x + (tA + tB))
  As := {x | x + tA ∈ C.As}
  Bs := {x | x + tB ∈ C.Bs}
  monoA := fun x y h => C.monoA (by linarith)
  monoB := fun x y h => C.monoB (by linarith)
  monoS := fun x y h => C.monoS (by linarith)
  lipA := fun x y h => by have := C.lipA (x + tA) (y + tA) (by linarith); linarith
  lipB := fun x y h => by have := C.lipB (x + tB) (y + tB) (by linarith); linarith
  lipS := fun x y h => by
    have := C.lipS (x + (tA + tB)) (y + (tA + tB)) (by linarith); linarith
  perA := fun x => by rw [show x + C.L + tA = x + tA + C.L by ring]; exact C.perA _
  perB := fun x => by rw [show x + C.L + tB = x + tB + C.L by ring]; exact C.perB _
  perS := fun x => by rw [show x + C.L + (tA + tB) = x + (tA + tB) + C.L by ring]; exact C.perS _
  closedAs := C.closedAs.preimage (continuous_id.add continuous_const)
  closedBs := C.closedBs.preimage (continuous_id.add continuous_const)
  perAs := fun x j hx => by
    show x + j * C.L + tA ∈ C.As
    rw [show x + j * C.L + tA = x + tA + j * C.L by ring]; exact C.perAs _ j hx
  perBs := fun x j hx => by
    show x + j * C.L + tB ∈ C.Bs
    rw [show x + j * C.L + tB = x + tB + j * C.L by ring]; exact C.perBs _ j hx
  suppA := fun x hx => C.suppA (x + tA) fun ε hε => by
    have := hx ε hε
    rwa [show x + tA - ε = x - ε + tA by ring, show x + tA + ε = x + ε + tA by ring]
  suppB := fun x hx => C.suppB (x + tB) fun ε hε => by
    have := hx ε hε
    rwa [show x + tB - ε = x - ε + tB by ring, show x + tB + ε = x + ε + tB by ring]
  domA := fun x hx u v huv => by
    have := C.domA (x + tA) hx (u + (tA + tB)) (v + (tA + tB)) (by linarith)
    show C.B (v - x + tB) - C.B (u - x + tB) ≤ C.S (v + (tA + tB)) - C.S (u + (tA + tB))
    rwa [show v + (tA + tB) - (x + tA) = v - x + tB by ring,
      show u + (tA + tB) - (x + tA) = u - x + tB by ring] at this
  domB := fun x hx u v huv => by
    have := C.domB (x + tB) hx (u + (tA + tB)) (v + (tA + tB)) (by linarith)
    show C.A (v - x + tA) - C.A (u - x + tA) ≤ C.S (v + (tA + tB)) - C.S (u + (tA + tB))
    rwa [show v + (tA + tB) - (x + tB) = v - x + tA by ring,
      show u + (tA + tB) - (x + tB) = u - x + tA by ring] at this
  hole := fun q hq u v huv hvu => by
    have := C.hole (q + (tA + tB)) (fun ε hε => by
      have := hq ε hε
      rwa [show q + ε + (tA + tB) = q + (tA + tB) + ε by ring,
        show q - ε + (tA + tB) = q + (tA + tB) - ε by ring] at this)
      (u + tA) (v + tA) (by linarith) (by linarith)
    show C.A (v + tA) - C.A (u + tA) + (C.B (q - u + tB) - C.B (q - v + tB)) ≤ v - u
    rwa [show q + (tA + tB) - (u + tA) = q - u + tB by ring,
      show q + (tA + tB) - (v + tA) = q - v + tB by ring,
      show v + tA - (u + tA) = v - u by ring] at this
  diam := fun k hk c₁ ℓ₁ c₂ ℓ₂ h1 h2 h12 hA hB => by
    refine C.diam k hk (c₁ + k * tA) ℓ₁ (c₂ + k * tB) ℓ₂ h1 h2 h12 (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨j, hj1, hj2⟩ := hA (x - tA) (by show x - tA + tA ∈ C.As; simpa using hx)
      exact ⟨j, by nlinarith, by nlinarith⟩
    · obtain ⟨j, hj1, hj2⟩ := hB (x - tB) (by show x - tB + tB ∈ C.Bs; simpa using hx)
      exact ⟨j, by nlinarith, by nlinarith⟩

/-- **Exchange** of `A` and `B`. -/
def swap : Cfg where
  L := C.L
  hL := C.hL
  A := C.B
  B := C.A
  S := C.S
  As := C.Bs
  Bs := C.As
  monoA := C.monoB
  monoB := C.monoA
  monoS := C.monoS
  lipA := C.lipB
  lipB := C.lipA
  lipS := C.lipS
  perA := C.perB
  perB := C.perA
  perS := C.perS
  closedAs := C.closedBs
  closedBs := C.closedAs
  perAs := C.perBs
  perBs := C.perAs
  suppA := C.suppB
  suppB := C.suppA
  domA := C.domB
  domB := C.domA
  hole := C.hole'
  diam := fun k hk c₁ ℓ₁ c₂ ℓ₂ h1 h2 h12 hA hB =>
    C.diam k hk c₂ ℓ₂ c₁ ℓ₁ h2 h1 (by linarith) hB hA

/-- **Reflection** `x ↦ -x`. -/
def reflect : Cfg where
  L := C.L
  hL := C.hL
  A := fun x => - C.A (-x)
  B := fun x => - C.B (-x)
  S := fun x => - C.S (-x)
  As := {x | -x ∈ C.As}
  Bs := {x | -x ∈ C.Bs}
  monoA := fun x y h => by have := C.monoA (neg_le_neg h); show -C.A (-x) ≤ -C.A (-y); linarith
  monoB := fun x y h => by have := C.monoB (neg_le_neg h); show -C.B (-x) ≤ -C.B (-y); linarith
  monoS := fun x y h => by have := C.monoS (neg_le_neg h); show -C.S (-x) ≤ -C.S (-y); linarith
  lipA := fun x y h => by have := C.lipA (-y) (-x) (by linarith); show -C.A (-y) - -C.A (-x) ≤ y - x; linarith
  lipB := fun x y h => by have := C.lipB (-y) (-x) (by linarith); show -C.B (-y) - -C.B (-x) ≤ y - x; linarith
  lipS := fun x y h => by have := C.lipS (-y) (-x) (by linarith); show -C.S (-y) - -C.S (-x) ≤ y - x; linarith
  perA := fun x => by
    have := C.perA (-(x + C.L))
    show -C.A (-(x + C.L)) = -C.A (-x) + _
    rw [show -x = -(x + C.L) + C.L by ring, this]; ring
  perB := fun x => by
    have := C.perB (-(x + C.L))
    show -C.B (-(x + C.L)) = -C.B (-x) + _
    rw [show -x = -(x + C.L) + C.L by ring, this]; ring
  perS := fun x => by
    have := C.perS (-(x + C.L))
    show -C.S (-(x + C.L)) = -C.S (-x) + _
    rw [show -x = -(x + C.L) + C.L by ring, this]; ring
  closedAs := C.closedAs.preimage continuous_neg
  closedBs := C.closedBs.preimage continuous_neg
  perAs := fun x j hx => by
    show -(x + j * C.L) ∈ C.As
    rw [show -(x + j * C.L) = -x + ((-j : ℤ) : ℝ) * C.L by push_cast; ring]
    exact C.perAs _ (-j) hx
  perBs := fun x j hx => by
    show -(x + j * C.L) ∈ C.Bs
    rw [show -(x + j * C.L) = -x + ((-j : ℤ) : ℝ) * C.L by push_cast; ring]
    exact C.perBs _ (-j) hx
  suppA := fun x hx => C.suppA (-x) fun ε hε => by
    have : -C.A (-(x - ε)) < -C.A (-(x + ε)) := hx ε hε
    rw [show -(x - ε) = -x + ε by ring, show -(x + ε) = -x - ε by ring] at this; linarith
  suppB := fun x hx => C.suppB (-x) fun ε hε => by
    have : -C.B (-(x - ε)) < -C.B (-(x + ε)) := hx ε hε
    rw [show -(x - ε) = -x + ε by ring, show -(x + ε) = -x - ε by ring] at this; linarith
  domA := fun x hx u v huv => by
    have := C.domA (-x) hx (-v) (-u) (by linarith)
    show -C.B (-(v - x)) - -C.B (-(u - x)) ≤ -C.S (-v) - -C.S (-u)
    rw [show -(v - x) = -v - -x by ring, show -(u - x) = -u - -x by ring]; linarith
  domB := fun x hx u v huv => by
    have := C.domB (-x) hx (-v) (-u) (by linarith)
    show -C.A (-(v - x)) - -C.A (-(u - x)) ≤ -C.S (-v) - -C.S (-u)
    rw [show -(v - x) = -v - -x by ring, show -(u - x) = -u - -x by ring]; linarith
  hole := fun q hq u v huv hvu => by
    have := C.hole (-q) (fun ε hε => by
      have : -C.S (-(q + ε)) - -C.S (-(q - ε)) < 2 * ε := hq ε hε
      rw [show -q + ε = -(q - ε) by ring, show -q - ε = -(q + ε) by ring]; linarith)
      (-v) (-u) (by linarith) (by linarith)
    show -C.A (-v) - -C.A (-u) + (-C.B (-(q - u)) - -C.B (-(q - v))) ≤ v - u
    rw [show -(q - u) = -q - -u by ring, show -(q - v) = -q - -v by ring]; linarith
  diam := fun k hk c₁ ℓ₁ c₂ ℓ₂ h1 h2 h12 hA hB => by
    refine C.diam k hk (-c₁ - ℓ₁) ℓ₁ (-c₂ - ℓ₂) ℓ₂ h1 h2 h12 (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨j, hj1, hj2⟩ := hA (-x) (by show - -x ∈ C.As; simpa using hx)
      exact ⟨-j, by push_cast; linarith, by push_cast; linarith⟩
    · obtain ⟨j, hj1, hj2⟩ := hB (-x) (by show - -x ∈ C.Bs; simpa using hx)
      exact ⟨-j, by push_cast; linarith, by push_cast; linarith⟩

end Cfg

end BridgePlan.Above
