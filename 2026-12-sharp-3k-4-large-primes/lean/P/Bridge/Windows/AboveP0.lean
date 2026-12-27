import P.Bridge.Windows.AboveMain

/-!
# Above four: Lemma P0, abstract part (`P0Stmt`)

w5 Lemma P0 after the solved trio: `A` and `B` are Lebesgue measure on arcs of length `1`. Then
(D1) gives `s = 1` on `[0,2]`; an exterior point `u ∈ (2, L-1)` of `A_* ∪ B_*` forces
`s = 1_{[0,2] ∪ [u,u+1]}`, hence `A_*, B_* ⊆ [0,1] ∪ {u}` and (D3) with `q = 1` or `q = 2`; otherwise
`A_*, B_* ⊆ [-1,2]`, the extreme excursions `s₀, t₀` satisfy `s₀ + t₀ ≤ 1` and (D3) with `q = 1`.
-/

open Set

namespace BridgePlan.Above

/-- Full increments on subintervals of an interval with full increment. -/
lemma full_sub {Ψ : ℝ → ℝ} (hm : Monotone Ψ) (hl : ∀ x y, x ≤ y → Ψ y - Ψ x ≤ y - x) {a b : ℝ}
    (h : Ψ b - Ψ a = b - a) {x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    Ψ y - Ψ x = y - x := by
  have := hl a x hax; have := hl y b hyb; have := hl x y hxy
  linarith

/-- A flat piece of positive length inside `[w, w+1]` makes the increment smaller than `1`. -/
lemma flat_lt {Ψ : ℝ → ℝ} (hl : ∀ x y, x ≤ y → Ψ y - Ψ x ≤ y - x) (hm : Monotone Ψ) {w x y : ℝ}
    (hwx : w ≤ x) (hxy : x < y) (hy : y ≤ w + 1) (hflat : Ψ y ≤ Ψ x) : Ψ (w + 1) - Ψ w < 1 := by
  have := hl w x hwx; have := hl y (w + 1) hy
  linarith

namespace Cfg

variable (C : Cfg)

/-- `S` is full on `[z, z+1]` when `z ∈ A_*` and `B` is full on `[0,1]`. -/
lemma S_full_of_A (hB : C.B 1 - C.B 0 = 1) {z : ℝ} (hz : z ∈ C.As) : C.S (z + 1) - C.S z = 1 := by
  have h1 := C.domA z hz z (z + 1) (by linarith)
  rw [sub_self, show z + 1 - z = 1 by ring] at h1
  have h2 := C.lipS z (z + 1) (by linarith)
  linarith

lemma S_full_of_B (hA : C.A 1 - C.A 0 = 1) {z : ℝ} (hz : z ∈ C.Bs) : C.S (z + 1) - C.S z = 1 :=
  C.swap.S_full_of_A hA hz

/-- Representatives in `[c, c + L)`. -/
lemma rep (c z : ℝ) : ∃ j : ℤ, c ≤ z + j * C.L ∧ z + j * C.L < c + C.L := by
  have hL := C.hL0
  refine ⟨-⌊(z - c) / C.L⌋, ?_, ?_⟩
  · have := Int.floor_le ((z - c) / C.L)
    rw [le_div_iff₀ hL] at this; push_cast; nlinarith
  · have := Int.lt_floor_add_one ((z - c) / C.L)
    rw [div_lt_iff₀ hL] at this; push_cast; nlinarith

end Cfg

/-- **w5 Lemma P0, abstract part.** -/
theorem p0Stmt : P0Stmt := by
  intro C0 cA cB hA0 hB0
  set C := C0.translate cA cB
  have hA : C.A 1 - C.A 0 = 1 := by
    show C0.A (1 + cA) - C0.A (0 + cA) = 1; rw [zero_add, add_comm]; exact hA0
  have hB : C.B 1 - C.B 0 = 1 := by
    show C0.B (1 + cB) - C0.B (0 + cB) = 1; rw [zero_add, add_comm]; exact hB0
  have hL := C.hL
  -- `[0,1] ⊆ A_*, B_*`
  have inA : ∀ x, 0 ≤ x → x ≤ 1 → x ∈ C.As := by
    intro x h0 h1
    apply C.suppA
    intro ε hε
    have e := full_sub C.monoA C.lipA (show C.A 1 - C.A 0 = 1 - 0 by linarith)
      (show 0 ≤ max (x - ε) 0 from le_max_right _ _) (show max (x - ε) 0 ≤ min (x + ε) 1 from
        max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) zero_le_one))
      (min_le_right _ _)
    have m1 := C.monoA (show x - ε ≤ max (x - ε) 0 from le_max_left _ _)
    have m2 := C.monoA (show min (x + ε) 1 ≤ x + ε from min_le_left _ _)
    have : 0 < min (x + ε) 1 - max (x - ε) 0 := by
      rcases le_total (x - ε) 0 with h | h <;> rcases le_total (x + ε) 1 with h' | h' <;>
        simp [max_eq_right, max_eq_left, min_eq_left, min_eq_right, h, h'] <;> linarith
    linarith
  have inB : ∀ x, 0 ≤ x → x ≤ 1 → x ∈ C.Bs := by
    intro x h0 h1
    apply C.suppB
    intro ε hε
    have e := full_sub C.monoB C.lipB (show C.B 1 - C.B 0 = 1 - 0 by linarith)
      (show 0 ≤ max (x - ε) 0 from le_max_right _ _) (show max (x - ε) 0 ≤ min (x + ε) 1 from
        max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) zero_le_one))
      (min_le_right _ _)
    have m1 := C.monoB (show x - ε ≤ max (x - ε) 0 from le_max_left _ _)
    have m2 := C.monoB (show min (x + ε) 1 ≤ x + ε from min_le_left _ _)
    have : 0 < min (x + ε) 1 - max (x - ε) 0 := by
      rcases le_total (x - ε) 0 with h | h <;> rcases le_total (x + ε) 1 with h' | h' <;>
        simp [max_eq_right, max_eq_left, min_eq_left, min_eq_right, h, h'] <;> linarith
    linarith
  -- `S` full on `[z, z+1]` for `z ∈ A_* ∪ B_*`
  have Sfull : ∀ z, z ∈ C.As ∨ z ∈ C.Bs → C.S (z + 1) - C.S z = 1 := by
    rintro z (hz | hz)
    · exact C.S_full_of_A hB hz
    · exact C.S_full_of_B hA hz
  have S02 : C.S 2 - C.S 0 = 2 := by
    have := Sfull 0 (Or.inl (inA 0 le_rfl zero_le_one))
    have := Sfull 1 (Or.inl (inA 1 zero_le_one le_rfl))
    rw [zero_add] at *; norm_num at *; linarith
  have Stot : C.S C.L - C.S 0 = 3 := by have := C.perS 0; rw [zero_add] at this; linarith
  -- periodicity of the Hausdorff sets
  have perAB : ∀ z (j : ℤ), z ∈ C.As ∨ z ∈ C.Bs → z + j * C.L ∈ C.As ∨ z + j * C.L ∈ C.Bs := by
    rintro z j (h | h)
    · exact Or.inl (C.perAs z j h)
    · exact Or.inr (C.perBs z j h)
  by_cases hex : ∃ u, (u ∈ C.As ∨ u ∈ C.Bs) ∧ 2 < u ∧ u < C.L - 1
  · -- Case A: an exterior point `u ∈ (2, L-1)`
    obtain ⟨u, hu, hu2, huL⟩ := hex
    have Su := Sfull u hu
    have m1 := C.monoS (show (2 : ℝ) ≤ u by linarith)
    have m2 := C.monoS (show u + 1 ≤ C.L by linarith)
    have flat1 : C.S u = C.S 2 := by linarith
    have flat2 : C.S C.L = C.S (u + 1) := by linarith
    -- every point of `A_* ∪ B_*` is `[0,1] ∪ {u}` modulo `L`
    have classify : ∀ z, z ∈ C.As ∨ z ∈ C.Bs → ∃ j : ℤ,
        (0 ≤ z + j * C.L ∧ z + j * C.L ≤ 1) ∨ z + j * C.L = u := by
      intro z hz
      obtain ⟨j, hj1, hj2⟩ := C.rep 0 z
      refine ⟨j, ?_⟩
      set w := z + j * C.L
      have hw := Sfull w (perAB z j hz)
      by_contra hne
      push Not at hne
      obtain ⟨hne1, hne2⟩ := hne
      rcases lt_or_ge u w with huw | huw
      · -- `w ∈ (u, L)`: flat piece `[max w (u+1), min (w+1) L]`
        have : C.S (w + 1) - C.S w < 1 := by
          rcases le_total w (u + 1) with h1 | h1
          · rcases le_total (w + 1) C.L with h2 | h2
            · exact flat_lt C.lipS C.monoS h1 (by linarith) le_rfl
                (by have := C.monoS h2; linarith)
            · exact flat_lt (y := C.L) C.lipS C.monoS h1 (by linarith) (by linarith) (by linarith)
          · exact flat_lt C.lipS C.monoS le_rfl (show w < min (w + 1) C.L from
              lt_min (by linarith) (by linarith)) (min_le_left _ _) (by
                have := C.monoS (min_le_right (w + 1) C.L)
                have := C.monoS h1
                linarith)
        linarith
      · have hwu : w < u := lt_of_le_of_ne huw (fun h => hne2 h)
        have hw1 : 1 < w := by
          by_contra h; push Not at h; exact absurd (hne1 hj1) (not_lt.2 h)
        -- `w ∈ (1, u)`: flat piece `[max w 2, min (w+1) u]`
        have : C.S (w + 1) - C.S w < 1 := by
          have hlo : max w 2 < min (w + 1) u := max_lt (lt_min (by linarith) hwu)
            (lt_min (by linarith) hu2)
          refine flat_lt C.lipS C.monoS (le_max_left _ _) hlo (min_le_left _ _) ?_
          have := C.monoS (min_le_right (w + 1) u)
          have := C.monoS (le_max_right w 2)
          linarith
        linarith
    -- position of `u` against `L/2`
    by_cases hlow : 2 * u < C.L
    · refine C.diam 1 le_rfl 0 u 0 u (by linarith) (by linarith) (by linarith) ?_ ?_
      · intro x hx
        obtain ⟨j, hj | hj⟩ := classify x (Or.inl hx)
        · exact ⟨j, by push_cast; linarith, by push_cast; linarith⟩
        · exact ⟨j, by push_cast; linarith, by push_cast; linarith⟩
      · intro x hx
        obtain ⟨j, hj | hj⟩ := classify x (Or.inr hx)
        · exact ⟨j, by push_cast; linarith, by push_cast; linarith⟩
        · exact ⟨j, by push_cast; linarith, by push_cast; linarith⟩
    by_cases hhigh : 2 * (C.L + 1 - u) < C.L
    · refine C.diam 1 le_rfl u (C.L + 1 - u) u (C.L + 1 - u) (by linarith) (by linarith)
        (by linarith) ?_ ?_
      · intro x hx
        obtain ⟨j, hj | hj⟩ := classify x (Or.inl hx)
        · exact ⟨j + 1, by push_cast; linarith, by push_cast; linarith⟩
        · exact ⟨j, by push_cast; linarith, by push_cast; linarith⟩
      · intro x hx
        obtain ⟨j, hj | hj⟩ := classify x (Or.inr hx)
        · exact ⟨j + 1, by push_cast; linarith, by push_cast; linarith⟩
        · exact ⟨j, by push_cast; linarith, by push_cast; linarith⟩
    push Not at hlow hhigh
    refine C.diam 2 (by norm_num) 0 2 0 2 (by norm_num) (by norm_num) (by linarith) ?_ ?_
    · intro x hx
      obtain ⟨j, hj | hj⟩ := classify x (Or.inl hx)
      · exact ⟨2 * j, by push_cast; linarith, by push_cast; linarith⟩
      · exact ⟨2 * j - 1, by push_cast; linarith, by push_cast; linarith⟩
    · intro x hx
      obtain ⟨j, hj | hj⟩ := classify x (Or.inr hx)
      · exact ⟨2 * j, by push_cast; linarith, by push_cast; linarith⟩
      · exact ⟨2 * j - 1, by push_cast; linarith, by push_cast; linarith⟩
  · -- Case B: all points of `A_* ∪ B_*` have representatives in `[-1, 2]`
    push Not at hex
    have rep2 : ∀ z, z ∈ C.As ∨ z ∈ C.Bs → ∃ j : ℤ, -1 ≤ z + j * C.L ∧ z + j * C.L ≤ 2 := by
      intro z hz
      obtain ⟨j, hj1, hj2⟩ := C.rep (-1) z
      refine ⟨j, hj1, ?_⟩
      by_contra h; push Not at h
      exact absurd (hex _ (perAB z j hz) h) (not_le.2 (by linarith))
    set T := Icc (-1 : ℝ) 2 ∩ (C.As ∪ C.Bs)
    have hTc : IsCompact T := isCompact_Icc.inter_right (C.closedAs.union C.closedBs)
    have hTne : T.Nonempty := ⟨0, ⟨by norm_num, by norm_num⟩, Or.inl (inA 0 le_rfl zero_le_one)⟩
    set ym := sInf T
    set yp := sSup T
    have hym : ym ∈ T := hTc.sInf_mem hTne
    have hyp : yp ∈ T := hTc.sSup_mem hTne
    have h0T : (0 : ℝ) ∈ T := ⟨⟨by norm_num, by norm_num⟩, Or.inl (inA 0 le_rfl zero_le_one)⟩
    have h1T : (1 : ℝ) ∈ T := ⟨⟨by norm_num, by norm_num⟩, Or.inl (inA 1 zero_le_one le_rfl)⟩
    have hym0 : ym ≤ 0 := csInf_le hTc.bddBelow h0T
    have hyp1 : 1 ≤ yp := le_csSup hTc.bddAbove h1T
    have Sym := Sfull ym hym.2
    have Syp := Sfull yp hyp.2
    -- masses of the three pieces
    have p1 : C.S 0 - C.S ym = 0 - ym :=
      full_sub C.monoS C.lipS (show C.S (ym + 1) - C.S ym = ym + 1 - ym by linarith) le_rfl hym0
        (by linarith [hym.1.1])
    have p3 : C.S (yp + 1) - C.S 2 = yp + 1 - 2 :=
      full_sub C.monoS C.lipS (show C.S (yp + 1) - C.S yp = yp + 1 - yp by linarith)
        hyp.1.2 (by linarith) le_rfl
    have htot : C.S (yp + 1) - C.S ym ≤ 3 := by
      have := C.perS ym
      have := C.monoS (show yp + 1 ≤ ym + C.L by linarith [hym.1.1, hyp.1.2])
      linarith
    have hsum : (0 - ym) + (yp - 1) ≤ 1 := by linarith
    refine C.diam 1 le_rfl ym (yp - ym) ym (yp - ym) (by linarith) (by linarith) (by linarith) ?_ ?_
    · intro x hx
      obtain ⟨j, hj1, hj2⟩ := rep2 x (Or.inl hx)
      have hmem : x + j * C.L ∈ T := ⟨⟨hj1, hj2⟩, Or.inl (C.perAs x j hx)⟩
      exact ⟨j, by push_cast; linarith [csInf_le hTc.bddBelow hmem],
        by push_cast; linarith [le_csSup hTc.bddAbove hmem]⟩
    · intro x hx
      obtain ⟨j, hj1, hj2⟩ := rep2 x (Or.inr hx)
      have hmem : x + j * C.L ∈ T := ⟨⟨hj1, hj2⟩, Or.inr (C.perBs x j hx)⟩
      exact ⟨j, by push_cast; linarith [csInf_le hTc.bddBelow hmem],
        by push_cast; linarith [le_csSup hTc.bddAbove hmem]⟩

end BridgePlan.Above
