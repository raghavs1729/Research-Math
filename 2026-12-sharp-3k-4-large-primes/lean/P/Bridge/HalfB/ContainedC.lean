import P.Bridge.HalfB.ContainedB

/-!
# Block `HalfB`: Proposition w8b-contained, identification of `A` and `B`

w8b-s5.tex, proof of Proposition w8b-contained, "Identifying `A` and `B`". After the last lengths:
`α_a = α_b = q̂`, `σ_a = σ_b = 0`, `T_a ∩ [0, q] = T_b ∩ [0, q] = S_c ∩ [0, q]`, `h_a = h_b`,
`d_V = 2n − 2 − v_V` (`w_V = 0`), `a_a = a_b = 0`, `e = 0`. With `v_V = t_V − q̂` and
`H'_V = H_V ∩ [0, v_V]`:
* `n = 1`: `v_V = d_V = 0`;
* `n ≥ 2`: `max H'_V = v_V` (seam paths); the seam colourings of `a` (pair `c, b`) and `b` (pair
  `c, a`), with `c` blue, are tight colourings for `H'_V` (Lemma w8b-colour with `v = v_V`,
  `card_H_G`), with seam length `≥ v_V + 3` (contact3); `μ_a = μ_b`; `Tight.tight_same`.
Then `H_a = H_b`, `t_a = t_b`, `m_a = m_b`, `L_a = L_b`, `V_a = V_b`, `S_a ∩ [0, q] = S_b ∩ [0, q]`
(both `J_c`) and both full on `(q, N − m]`: `S_a = S_b`, of size `R`, contradicting `S5.ident`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity Local Config

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {K : Config p} {N : ℤ}

namespace Config

/-- Reflection of interiors when `d_X = 0`, any order of the other two. -/
theorem refl' {n : ℤ} {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z) (hd : K.d n X = 0)
    {w : ℤ} (hw : w ∈ K.J n) : w ∈ K.V n Y ↔ K.Qs - w ∉ K.V n Z := by
  have hw' : K.Qs - w ∈ K.J n := by simp only [J, mem_Icc] at hw ⊢; omega
  rcases others hXY hYZ hXZ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := refl_of_d0 (K := K) hd hw'
    rw [sub_sub_cancel] at this
    constructor
    · intro h1 h2; exact (this.1 h2) h1
    · intro h1; by_contra h2; exact h1 (this.2 h2)
  · exact refl_of_d0 (K := K) hd hw

end Config

namespace S5

variable (hS : S5 K N)
include hS

/-- One side of the identification: the facts about `H_V` above `v_V`, and for `n ≥ 2` the tight
seam colouring for `H'_V`. -/
theorem side_facts {V W c : Fin 3} (hVW : V ≠ W) (hWc : W ≠ c) (hVc : V ≠ c)
    (hαW : K.aa N W = K.q + 1) (hαc : K.aa N c ≤ K.q + 1) (hT : K.TT N V = K.Sq c)
    (htV : K.q + 1 ≤ K.t N V) (hdV : K.d N V = 2 * (K.h N V - K.s c) - 2 - (K.t N V - K.q - 1))
    (hmax : ∀ l, K.x l ≤ K.x V) (μ : Fin 3 → ℤ) (μmem : ∀ i, μ i ∈ K.V N i)
    (μmin : ∀ i, ∀ w ∈ K.V N i, μ i ≤ w) :
    (∀ w, w ∈ K.H N V ↔ (w ≤ K.t N V - K.q - 1 ∧ w ∈ K.H N V) ∨
      (K.t N V - K.q - 1 < w ∧ w ≤ K.t N V ∧ K.t N V - w ∈ K.Sq c)) ∧
    K.t N V - K.q - 1 + 3 ≤ K.Qs - μ c - μ W ∧
    (2 ≤ ((K.H N V).filter (fun w => w ≤ K.t N V - K.q - 1)).card →
      ∃ cl : Tight.Col ((K.H N V).filter (fun w => w ≤ K.t N V - K.q - 1)) (K.t N V - K.q - 1)
          (K.Qs - μ c - μ W) (K.blueC N c (μ c) (K.Qs - μ c - μ W))
          (K.redC N W (μ c) (K.Qs - μ c - μ W)),
        ((Tight.blanks (K.Qs - μ c - μ W) (K.blueC N c (μ c) (K.Qs - μ c - μ W))
          (K.redC N W (μ c) (K.Qs - μ c - μ W))).card : ℤ) +
          2 * (Tight.G ((K.H N V).filter (fun w => w ≤ K.t N V - K.q - 1))
            (K.t N V - K.q - 1)).card ≤ K.t N V - K.q - 1 ∧
        ((Tight.blanks (K.Qs - μ c - μ W) (K.blueC N c (μ c) (K.Qs - μ c - μ W))
          (K.redC N W (μ c) (K.Qs - μ c - μ W))).card : ℤ) = K.d N V) ∧
    (((K.H N V).filter (fun w => w ≤ K.t N V - K.q - 1)).card = 1 → K.t N V = K.q + 1 ∧
      K.d N V = 0) := by
  classical
  have hn := hS.n_nn
  set v := K.t N V - K.q - 1 with hv
  set H' := (K.H N V).filter (fun w => w ≤ v) with hH'
  -- above `v`
  have habove : ∀ w, (w ∈ K.H N V ∧ v < w) ↔ (w ≤ K.t N V ∧ K.t N V - w ∈ K.Sq c) := by
    intro w
    rw [← hT]
    constructor
    · rintro ⟨hw, hlt⟩
      exact ⟨le_t hw, mem_filter.2 ⟨mem_Icc.2 ⟨by have := le_t hw; omega, by omega⟩,
        by rwa [sub_sub_cancel]⟩⟩
    · rintro ⟨hle, hm⟩
      obtain ⟨h1, h2⟩ := mem_filter.1 hm
      rw [sub_sub_cancel] at h2
      exact ⟨h2, by have := mem_Icc.1 h1; omega⟩
  have hcnt : cnt (K.H N V) v = K.s c := by
    have := card_TT (K := K) N V
    rw [hT, card_Sq, uu_eq] at this
    rw [this]; congr 1; ring
  have hcard : ((K.H N V).card : ℤ) = H'.card + K.s c := by
    have e := card_filter_add_card_filter_not (s := K.H N V) (fun w => w ≤ v)
    unfold cnt at hcnt
    have e2 : (K.H N V).filter (fun w => ¬ w ≤ v) = (K.H N V).filter (fun w => v < w) := by
      congr 1; ext w; simp only [not_le]
    rw [e2] at e
    have : ((H'.card + ((K.H N V).filter (fun w => v < w)).card : ℕ) : ℤ) = (K.H N V).card := by
      exact_mod_cast e
    push_cast at this; omega
  have hh : K.h N V = ((K.H N V).card : ℤ) := rfl
  have h0 : (0 : ℤ) ∈ H' := mem_filter.2 ⟨zero_mem_H hn V, by omega⟩
  have hsub : H' ⊆ K.H N V := filter_subset _ _
  -- seam length
  have hlen : v + 3 ≤ K.Qs - μ c - μ W := by
    obtain ⟨y, hy, z, hz, hb⟩ := hS.c3 V hmax
    have hm : max (K.aa N (j3 V)) (K.aa N (k3 V)) ≤ K.q + 1 := by
      rcases others hVW hWc hVc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact max_le hαW.le hαc
      · rw [← h1, ← h2]; exact max_le hαc hαW.le
    rcases others hVW hWc hVc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1] at hy; rw [← h2] at hz
      have := μmin W y hy; have := μmin c z hz; omega
    · rw [← h1] at hz; rw [← h2] at hy
      have := μmin W z hz; have := μmin c y hy; omega
  have hd0 := d_nonneg (K := K) N V
  refine ⟨fun w => ?_, hlen, fun hn2 => ?_, fun hn1 => ?_⟩
  · constructor
    · intro hw
      by_cases hwv : w ≤ v
      · exact Or.inl ⟨hwv, hw⟩
      · exact Or.inr ⟨by omega, (habove w).1 ⟨hw, by omega⟩⟩
    · rintro (⟨-, hw⟩ | ⟨h1, h2, h3⟩)
      · exact hw
      · exact ((habove w).2 ⟨h2, h3⟩).1
  · -- `v ∈ H_V`
    have hvH : v ∈ H' := by
      by_contra hvn
      have hne : H'.Nonempty := ⟨0, h0⟩
      set vs := H'.max' hne
      have hvs : vs ∈ H' := max'_mem _ _
      have hvsle : vs ≤ v := (mem_filter.1 hvs).2
      have hvslt : vs < v := lt_of_le_of_ne hvsle (fun e => hvn (e ▸ hvs))
      have hvs0 : 0 ≤ vs := H_nonneg (hsub hvs)
      have ea := hS.path' hVW hWc hVc vs hvs0 (by omega) (by omega)
      have hc2 : cnt (K.H N V) vs = cnt (K.H N V) v := by
        unfold cnt; congr 2; ext w; simp only [mem_filter]
        constructor
        · rintro ⟨hw, hlt⟩
          refine ⟨hw, lt_of_not_ge fun hle => ?_⟩
          have := le_max' H' w (mem_filter.2 ⟨hw, hle⟩); omega
        · rintro ⟨hw, hlt⟩; exact ⟨hw, by omega⟩
      rw [hc2, hcnt] at ea
      simp only [cc] at ea
      omega
    have hv1 : 1 ≤ v := by
      by_contra hv0
      have : H' ⊆ {0} := fun w hw => by
        have := H_nonneg (hsub hw); have := (mem_filter.1 hw).2
        rw [mem_singleton]; omega
      have := card_le_card this; simp at this; omega
    have cl := K.col' (n := N) (i := V) (a := c) (b := W) hVc hWc.symm hVW hsub h0 hvH
      (fun w hw => (mem_filter.1 hw).2) hv1 (μmem c) (μmem W) (by omega)
    have ble := K.blank_le (n := N) (i := V) (a := c) (b := W) hVc hWc.symm hVW (μmem c) (μmem W)
    have hG := Tight.card_H_G (H := H') (t := v) (fun w hw => H_nonneg (hsub hw))
      (fun w hw => (mem_filter.1 hw).2) h0 (by omega)
    have ht : ((Tight.blanks (K.Qs - μ c - μ W) (K.blueC N c (μ c) (K.Qs - μ c - μ W))
        (K.redC N W (μ c) (K.Qs - μ c - μ W))).card : ℤ) + 2 * (Tight.G H' v).card ≤ v := by
      omega
    have P := Tight.pair_of cl ht cl.b0 cl.rk (by omega)
    have hge := P.blanks_ge
    exact ⟨cl, ht, by omega⟩
  · -- `n = 1`
    omega

end S5

end BridgePlan.HalfB
