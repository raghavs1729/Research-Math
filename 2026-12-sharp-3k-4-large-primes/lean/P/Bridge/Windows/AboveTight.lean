import P.Bridge.Windows.AboveCfg

/-!
# Above four: tight spans

`isClosed_supp`: the support points of a monotone primitive form a closed set. `tight`: a primitive
with mass `1` on `[c, c + ℓ]` has its mass on `[u, v] ⊆ [c, c+ℓ]` with both ends support points.
`Spans C a b`: `A, B` carry their mass on `[0,a]`, `[0,b]`, `1 ≤ a, b ≤ 2`, the four ends are support
points (w5 "tight spans").
-/

open Set

namespace BridgePlan.Above

theorem isClosed_supp {Ψ : ℝ → ℝ} (hm : Monotone Ψ) : IsClosed {x | InSupp Ψ x} := by
  apply isClosed_of_closure_subset
  intro x hx ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx (ε / 2) (by linarith)
  rw [Real.dist_eq, abs_lt] at hxy
  have := hy (ε / 2) (by linarith)
  have := hm (show x - ε ≤ y - ε / 2 by linarith)
  have := hm (show y + ε / 2 ≤ x + ε by linarith)
  linarith

/-- **Tight span** inside an arc carrying mass `1`. -/
theorem tight {Ψ : ℝ → ℝ} (hm : Monotone Ψ) (hc : Continuous Ψ) {c ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h : Ψ (c + ℓ) - Ψ c = 1) :
    ∃ u v, c ≤ u ∧ u ≤ v ∧ v ≤ c + ℓ ∧ Ψ v - Ψ u = 1 ∧ InSupp Ψ u ∧ InSupp Ψ v := by
  set Z := Icc c (c + ℓ) ∩ {x | InSupp Ψ x}
  have hZc : IsCompact Z := isCompact_Icc.inter_right (isClosed_supp hm)
  have hZne : Z.Nonempty := by
    obtain ⟨x, hx, hs⟩ := exists_supp_of_lt hm hc (show c ≤ c + ℓ by linarith) (by linarith)
    exact ⟨x, ⟨hx.1.le, hx.2.le⟩, hs⟩
  set u := sInf Z
  set v := sSup Z
  have hu : u ∈ Z := hZc.sInf_mem hZne
  have hv : v ∈ Z := hZc.sSup_mem hZne
  have huv : u ≤ v := csInf_le_csSup hZne hZc.bddBelow hZc.bddAbove
  have e1 : Ψ c = Ψ u := by
    apply eq_of_no_supp hm hc hu.1.1
    intro x hx hs
    have : u ≤ x := csInf_le hZc.bddBelow ⟨⟨hx.1.le, by linarith [hx.2, hv.1.2]⟩, hs⟩
    linarith [hx.2]
  have e2 : Ψ v = Ψ (c + ℓ) := by
    apply eq_of_no_supp hm hc hv.1.2
    intro x hx hs
    have : x ≤ v := le_csSup hZc.bddAbove ⟨⟨by linarith [hx.1, hu.1.1], hx.2.le⟩, hs⟩
    linarith [hx.1]
  exact ⟨u, v, hu.1.1, huv, hv.1.2, by linarith, hu.2, hv.2⟩

/-- Spans `[0,a]`, `[0,b]` with ends in the supports. -/
structure Spans (C : Cfg) (a b : ℝ) : Prop where
  ha1 : 1 ≤ a
  ha2 : a ≤ 2
  hb1 : 1 ≤ b
  hb2 : b ≤ 2
  massA : C.A a - C.A 0 = 1
  massB : C.B b - C.B 0 = 1
  sA0 : InSupp C.A 0
  sAa : InSupp C.A a
  sB0 : InSupp C.B 0
  sBb : InSupp C.B b

/-- From masses on arcs of lengths `≤ 2` to tight spans (after a translation). -/
theorem spans_of_arcs (C : Cfg) {cA cB ℓA ℓB : ℝ} (hA0 : 0 ≤ ℓA) (hB0 : 0 ≤ ℓB) (hA2 : ℓA ≤ 2)
    (hB2 : ℓB ≤ 2) (hA : C.A (cA + ℓA) - C.A cA = 1) (hB : C.B (cB + ℓB) - C.B cB = 1) :
    ∃ uA uB a b, a ≤ ℓA ∧ b ≤ ℓB ∧ Spans (C.translate uA uB) a b := by
  obtain ⟨uA, vA, h1, h2, h3, h4, h5, h6⟩ := tight C.monoA C.contA hA0 hA
  obtain ⟨uB, vB, k1, k2, k3, k4, k5, k6⟩ := tight C.monoB C.contB hB0 hB
  have la := C.lipA uA vA h2
  have lb := C.lipB uB vB k2
  refine ⟨uA, uB, vA - uA, vB - uB, by linarith, by linarith, ⟨by linarith, by linarith,
    by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · show C.A (vA - uA + uA) - C.A (0 + uA) = 1
    rw [sub_add_cancel, zero_add]; exact h4
  · show C.B (vB - uB + uB) - C.B (0 + uB) = 1
    rw [sub_add_cancel, zero_add]; exact k4
  · intro ε hε; show C.A (0 - ε + uA) < C.A (0 + ε + uA)
    have := h5 ε hε; rwa [show 0 - ε + uA = uA - ε by ring, show 0 + ε + uA = uA + ε by ring]
  · intro ε hε; show C.A (vA - uA - ε + uA) < C.A (vA - uA + ε + uA)
    have := h6 ε hε; rwa [show vA - uA - ε + uA = vA - ε by ring, show vA - uA + ε + uA = vA + ε by ring]
  · intro ε hε; show C.B (0 - ε + uB) < C.B (0 + ε + uB)
    have := k5 ε hε; rwa [show 0 - ε + uB = uB - ε by ring, show 0 + ε + uB = uB + ε by ring]
  · intro ε hε; show C.B (vB - uB - ε + uB) < C.B (vB - uB + ε + uB)
    have := k6 ε hε; rwa [show vB - uB - ε + uB = vB - ε by ring, show vB - uB + ε + uB = vB + ε by ring]

/-- `σ = S(a+b) - S(0) ≥ 1` (by (D1) at the support point `0` of `A`). -/
theorem sigma_ge_one (C : Cfg) {a b : ℝ} (h : Spans C a b) : 1 ≤ C.S (a + b) - C.S 0 := by
  have := C.domA 0 (C.suppA 0 h.sA0) 0 (a + b) (by linarith [h.ha1, h.hb1])
  simp only [sub_zero] at this
  have := C.monoB (show b ≤ a + b by linarith [h.ha1])
  linarith [h.massB]

/-- `σ ≤ 3`. -/
theorem sigma_le_three (C : Cfg) {a b : ℝ} (h : Spans C a b) : C.S (a + b) - C.S 0 ≤ 3 := by
  have h1 := C.monoS (show a + b ≤ C.L by linarith [h.ha2, h.hb2, C.hL])
  have h2 := C.perS 0
  rw [zero_add] at h2
  linarith

end BridgePlan.Above
