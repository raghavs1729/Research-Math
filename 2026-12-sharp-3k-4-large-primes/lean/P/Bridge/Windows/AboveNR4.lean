import P.Bridge.Windows.AboveNR3

/-!
# Above four: the tripling argument (end of w5 Lemma noreversal, and of Case 1 of equalspans in
the same shape)

`tripling`: a configuration in which `A` and `B` both have density `1_K`, `K = [0,α] ∪ [c,a]`
(`α + (a - c) = 1`, `2α < c`, `1 < c`, `a - c ≤ α`, `a ≤ 2`) is impossible: `s = 1_{K+K}` with
`K + K = [0,2α] ∪ [c,c+1] ∪ [2c,2a]`; every point `x` of `A_* ∪ B_*` has `x + K ⊆ K + K`, so it is in
`K` or of the form `2c + t`; in the second case `3A_*, 3B_*` lie in one arc of length `≤ 2` ((D3)
with `q = 3`), otherwise `A_*, B_* ⊆ [0,a]` ((D3) with `q = 1`).
-/

open Set

namespace BridgePlan.Above

/-- A positive-length interval cannot be both full and flat for `S`. -/
lemma full_flat_contra (C : Cfg) {x y x' y' : ℝ} (hfull : C.S y - C.S x = y - x)
    (hflat : C.S y' ≤ C.S x') (hlo : max x x' < min y y') : False := by
  have hx := le_max_left x x'; have hx' := le_max_right x x'
  have hy := min_le_left y y'; have hy' := min_le_right y y'
  have := full_sub C.monoS C.lipS hfull hx hlo.le hy
  have m1 := C.monoS hx'; have m2 := C.monoS hy'
  linarith

/-- Points of a full piece of a primitive are support points. -/
lemma inSupp_of_full {Ψ : ℝ → ℝ} (hm : Monotone Ψ) (hl : ∀ x y, x ≤ y → Ψ y - Ψ x ≤ y - x)
    {lo hi x : ℝ} (hfull : Ψ hi - Ψ lo = hi - lo) (h1 : lo ≤ x) (h2 : x ≤ hi) (hlt : lo < hi) :
    InSupp Ψ x := by
  intro ε hε
  have e := full_sub hm hl hfull (show lo ≤ max (x - ε) lo from le_max_right _ _)
    (show max (x - ε) lo ≤ min (x + ε) hi from max_le (le_min (by linarith) (by linarith))
      (le_min (by linarith) hlt.le)) (min_le_right _ _)
  have m1 := hm (show x - ε ≤ max (x - ε) lo from le_max_left _ _)
  have m2 := hm (show min (x + ε) hi ≤ x + ε from min_le_left _ _)
  have : 0 < min (x + ε) hi - max (x - ε) lo := by
    rcases le_total (x - ε) lo with h | h <;> rcases le_total (x + ε) hi with h' | h' <;>
      simp [max_eq_right, max_eq_left, min_eq_left, min_eq_right, h, h'] <;> linarith
  linarith

/-- **The tripling argument.** -/
theorem tripling (C : Cfg) (a α c : ℝ) (ha2 : a ≤ 2) (hα0 : 0 < α) (hsum : α + (a - c) = 1)
    (h2α : 2 * α < c) (hc1 : 1 < c) (hca : c ≤ a) (hβα : a - c ≤ α)
    (hA1 : C.A α - C.A 0 = α) (hA2 : C.A c = C.A α) (hA3 : C.A a - C.A c = a - c)
    (hB1 : C.B α - C.B 0 = α) (hB2 : C.B c = C.B α) (hB3 : C.B a - C.B c = a - c) : False := by
  have hL := C.hL
  -- support points
  have sA1 : ∀ x, 0 ≤ x → x ≤ α → x ∈ C.As := fun x h1 h2 =>
    C.suppA x (inSupp_of_full C.monoA C.lipA (by linarith) h1 h2 hα0)
  have sB1 : ∀ x, 0 ≤ x → x ≤ α → x ∈ C.Bs := fun x h1 h2 =>
    C.suppB x (inSupp_of_full C.monoB C.lipB (by linarith) h1 h2 hα0)
  -- `S` full on `x + [0,α]` and `x + [c,a]` for `x ∈ A_* ∪ B_*`
  have fullα : ∀ x, x ∈ C.As ∨ x ∈ C.Bs → C.S (x + α) - C.S x = α := by
    rintro x (hx | hx)
    · have := C.domA x hx x (x + α) (by linarith)
      rw [sub_self, show x + α - x = α by ring] at this
      have := C.lipS x (x + α) (by linarith); linarith
    · have := C.domB x hx x (x + α) (by linarith)
      rw [sub_self, show x + α - x = α by ring] at this
      have := C.lipS x (x + α) (by linarith); linarith
  have fullca : ∀ x, x ∈ C.As ∨ x ∈ C.Bs → C.S (x + a) - C.S (x + c) = a - c := by
    rintro x (hx | hx)
    · have := C.domA x hx (x + c) (x + a) (by linarith)
      rw [show x + a - x = a by ring, show x + c - x = c by ring] at this
      have := C.lipS (x + c) (x + a) (by linarith); linarith
    · have := C.domB x hx (x + c) (x + a) (by linarith)
      rw [show x + a - x = a by ring, show x + c - x = c by ring] at this
      have := C.lipS (x + c) (x + a) (by linarith); linarith
  -- `c` and `a` are in `A_*` too
  have hsAc : ∀ x, c ≤ x → x ≤ a → x ∈ C.As ∨ x ∈ C.Bs := by
    intro x h1 h2
    rcases hca.lt_or_eq with hlt | heq
    · exact Or.inl (C.suppA x (inSupp_of_full C.monoA C.lipA hA3 h1 h2 hlt))
    · exfalso; linarith
  have h0 : (0 : ℝ) ∈ C.As ∨ (0 : ℝ) ∈ C.Bs := Or.inl (sA1 0 le_rfl hα0.le)
  have hα : α ∈ C.As ∨ α ∈ C.Bs := Or.inl (sA1 α hα0.le le_rfl)
  have hβ0 : 0 < a - c := by
    by_contra hle; push Not at hle
    have hca' : c = a := by linarith
    -- then `α = 1` and `2 < c ≤ 2`: impossible
    linarith
  have hc' := hsAc c le_rfl hca
  have ha' := hsAc a hca le_rfl
  -- the three full arcs
  have F1 : C.S (2 * α) - C.S 0 = 2 * α := by
    have := fullα 0 h0; have := fullα α hα
    rw [zero_add] at *; rw [show 2 * α = α + α by ring]; linarith
  have F2 : C.S (c + 1) - C.S c = 1 := by
    have e1 := fullα c hc'
    have e2 := fullα a ha'
    have := full_sub C.monoS C.lipS (show C.S (a + α) - C.S a = a + α - a by linarith)
      (show a ≤ c + α by linarith) (show c + α ≤ a + α by linarith) le_rfl
    rw [show c + 1 = a + α by linarith]
    linarith
  have F3 : C.S (2 * a) - C.S (2 * c) = 2 * (a - c) := by
    have e1 := fullca c hc'; have e2 := fullca a ha'
    rw [show 2 * a = a + a by ring, show 2 * c = c + c by ring]
    rw [show c + a = a + c by ring] at e1
    linarith
  have Stot := C.perS 0
  rw [zero_add] at Stot
  have m1 := C.monoS (show 2 * α ≤ c by linarith)
  have m2 := C.monoS (show c + 1 ≤ 2 * c by linarith)
  have m3 := C.monoS (show 2 * a ≤ C.L by linarith)
  have G1 : C.S c = C.S (2 * α) := by linarith
  have G2 : C.S (2 * c) = C.S (c + 1) := by linarith
  have G3 : C.S C.L = C.S (2 * a) := by linarith
  have G3' : C.S 0 = C.S (2 * a - C.L) := by
    have := C.perS (2 * a - C.L); rw [sub_add_cancel] at this; linarith
  have G1' : C.S (C.L + c) = C.S (C.L + 2 * α) := by
    have p1 := C.perS c; have p2 := C.perS (2 * α)
    rw [add_comm C.L c, add_comm C.L (2 * α)]; linarith
  -- classification of points of `A_* ∪ B_*`
  have classify : ∀ x, x ∈ C.As ∨ x ∈ C.Bs → ∃ j : ℤ,
      (0 ≤ x + j * C.L ∧ x + j * C.L ≤ α) ∨ (c ≤ x + j * C.L ∧ x + j * C.L ≤ a) ∨
      (2 * c ≤ x + j * C.L ∧ x + j * C.L ≤ 2 * a - α ∧
        0 ≤ 3 * c + (x + j * C.L - 2 * c) - C.L ∧
        3 * c + (x + j * C.L - 2 * c) - C.L ≤ 3 * α - 1) := by
    intro x hx
    obtain ⟨j, hj1, hj2⟩ := C.rep (2 * a - C.L) x
    refine ⟨j, ?_⟩
    set w := x + j * C.L
    have hw : w ∈ C.As ∨ w ∈ C.Bs := by
      rcases hx with hx | hx
      · exact Or.inl (C.perAs x j hx)
      · exact Or.inr (C.perBs x j hx)
    have fw : C.S (w + α) - C.S w = (w + α) - w := by have := fullα w hw; linarith
    by_contra hne
    push Not at hne
    obtain ⟨n1, n2, n3⟩ := hne
    rcases lt_or_ge w 0 with hw0 | hw0
    · exact full_flat_contra C fw G3'.le (by rw [max_eq_left hj1]; exact lt_min (by linarith) hw0)
    have hwα : α < w := n1 hw0
    rcases lt_or_ge w c with hwc | hwc
    · exact full_flat_contra C fw G1.le (max_lt (lt_min (by linarith) hwc)
        (lt_min (by linarith) h2α))
    have hwa : a < w := n2 hwc
    rcases lt_or_ge w (2 * c) with hw2c | hw2c
    · exact full_flat_contra C fw G2.le (max_lt (lt_min (by linarith) hw2c)
        (lt_min (by linarith) (by linarith)))
    rcases le_or_gt w (2 * a - α) with hwe | hwe
    · have fc : C.S (w + a) - C.S (w + c) = (w + a) - (w + c) := by have := fullca w hw; linarith
      have y0 : 0 ≤ 3 * c + (w - 2 * c) - C.L := by
        by_contra hlt; push Not at hlt
        exact full_flat_contra C fc G3.le (by
          rw [max_eq_left (by linarith)]; exact lt_min (by linarith) (by linarith))
      have y1 : 3 * c + (w - 2 * c) - C.L ≤ 3 * α - 1 := by
        by_contra hlt; push Not at hlt
        exact full_flat_contra C fc G1'.le (max_lt (lt_min (by linarith) (by linarith))
          (lt_min (by linarith) (by linarith)))
      exact absurd (n3 hw2c hwe y0) (not_lt.2 y1)
    · exact full_flat_contra C fw G3.le (max_lt (lt_min (by linarith) (by linarith))
        (lt_min (by linarith) (by linarith)))
  -- the diameter contradiction
  have hβ2 : 2 * (a - c) ≤ 1 := by linarith
  by_cases hext : ∃ x, (x ∈ C.As ∨ x ∈ C.Bs) ∧ ∃ j : ℤ, 2 * c ≤ x + j * C.L ∧
      x + j * C.L ≤ 2 * a - α ∧ 0 ≤ 3 * c + (x + j * C.L - 2 * c) - C.L ∧
      3 * c + (x + j * C.L - 2 * c) - C.L ≤ 3 * α - 1
  · obtain ⟨x₀, -, j₀, e1, e2, e3, e4⟩ := hext
    set d := 3 * c - C.L
    have hd1 : d ≤ 3 * α - 1 := by simp only [d]; linarith
    have hd2 : 3 * α - 2 ≤ d := by simp only [d]; linarith
    have h3α : 3 * α ≤ 2 := by linarith
    set ℓ0 := min 0 d
    set len := max (3 * α) (d + 3 * (a - c)) - ℓ0
    have hlen0 : 0 ≤ len := by
      simp only [len, ℓ0]; have := le_max_left (3 * α) (d + 3 * (a - c))
      have := min_le_left 0 d; linarith
    have hlen2 : len ≤ 2 := by
      simp only [len, ℓ0]
      rcases le_total 0 d with hd | hd
      · rw [min_eq_left hd, sub_zero]; apply max_le <;> linarith
      · rw [min_eq_right hd, tsub_le_iff_right]; apply max_le <;> linarith
    have inarc : ∀ z, 0 ≤ z → z ≤ 3 * α → ℓ0 ≤ z ∧ z ≤ ℓ0 + len := by
      intro z h1 h2
      simp only [len, ℓ0]
      constructor
      · linarith [min_le_left 0 d]
      · linarith [le_max_left (3 * α) (d + 3 * (a - c))]
    have inarc2 : ∀ z, d ≤ z → z ≤ d + 3 * (a - c) → ℓ0 ≤ z ∧ z ≤ ℓ0 + len := by
      intro z h1 h2
      simp only [len, ℓ0]
      constructor
      · linarith [min_le_right 0 d]
      · linarith [le_max_right (3 * α) (d + 3 * (a - c))]
    have cond : ∀ x, x ∈ C.As ∨ x ∈ C.Bs → ∃ j : ℤ, ℓ0 ≤ ((3 : ℕ) : ℝ) * x + j * C.L ∧
        ((3 : ℕ) : ℝ) * x + j * C.L ≤ ℓ0 + len := by
      intro x hx
      obtain ⟨j, hc1 | hc2 | ⟨hc3, hc4, hc5, hc6⟩⟩ := classify x hx
      · refine ⟨3 * j, ?_⟩
        have := inarc (3 * (x + j * C.L)) (by linarith) (by linarith)
        push_cast; constructor <;> linarith [this.1, this.2]
      · refine ⟨3 * j - 1, ?_⟩
        have := inarc2 (3 * (x + j * C.L) - C.L) (by simp only [d]; linarith) (by simp only [d]; linarith)
        push_cast; constructor <;> linarith [this.1, this.2]
      · refine ⟨3 * j - 2, ?_⟩
        have := inarc (3 * (x + j * C.L) - 2 * C.L) (by linarith) (by linarith)
        push_cast; constructor <;> linarith [this.1, this.2]
    exact C.diam 3 (by norm_num) ℓ0 len ℓ0 len hlen0 hlen0 (by linarith)
      (fun x hx => cond x (Or.inl hx)) (fun x hx => cond x (Or.inr hx))
  · push Not at hext
    have cond : ∀ x, x ∈ C.As ∨ x ∈ C.Bs → ∃ j : ℤ, 0 ≤ ((1 : ℕ) : ℝ) * x + j * C.L ∧
        ((1 : ℕ) : ℝ) * x + j * C.L ≤ 0 + a := by
      intro x hx
      obtain ⟨j, hc1 | hc2 | ⟨hc3, hc4, hc5, hc6⟩⟩ := classify x hx
      · exact ⟨j, by push_cast; linarith, by push_cast; linarith⟩
      · exact ⟨j, by push_cast; linarith, by push_cast; linarith⟩
      · exact absurd hc6 (not_le.2 (hext x hx j hc3 hc4 hc5))
    exact C.diam 1 le_rfl 0 a 0 a (by linarith) (by linarith) (by linarith)
      (fun x hx => cond x (Or.inl hx)) (fun x hx => cond x (Or.inr hx))

end BridgePlan.Above
