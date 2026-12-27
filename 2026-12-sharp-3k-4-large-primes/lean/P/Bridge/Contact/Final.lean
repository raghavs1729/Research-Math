import P.Bridge.Contact.Step8

/-!
# 6.4: the final refutation of Prop. strict (paper w5-contact.tex)

On `Cells`, with (W) in the form `¬ Cs.Alt1` and the trace pair bound for two sets `KA`, `KB` with
`KA + B ⊆ A + B`, `A + KB ⊆ A + B`: the first and the second form are impossible, hence (with
`Cells.classify`) the equality case is impossible.
-/

open Set Finset MeasureTheory
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

set_option linter.unusedSectionVars false

variable {N : ℝ} [hN : Fact (0 < N)]

/-! ### helpers -/

/-- a point in two moved arcs: the difference of the shifts is in `H + [−c₁, c₂]` -/
lemma shift_of_two {H : Finset (AddCircle N)} (hH : IsFinSub H) {x : AddCircle N}
    {σ τ₁ τ₂ c₁ c₂ : ℝ} (h1 : x ∈ hset H (σ + τ₁) c₁) (h2 : x ∈ hset H (σ + τ₂) c₂) :
    ∃ η ∈ H, ∃ e : ℝ, -c₁ ≤ e ∧ e ≤ c₂ ∧ ((τ₁ - τ₂ : ℝ) : AddCircle N) = η + e := by
  obtain ⟨η₁, hη₁, h1⟩ := mem_iUnion₂.1 h1
  obtain ⟨_, ⟨s₁, hs₁, rfl⟩, he₁⟩ := Set.mem_vadd_set.1 h1
  obtain ⟨η₂, hη₂, h2⟩ := mem_iUnion₂.1 h2
  obtain ⟨_, ⟨s₂, hs₂, rfl⟩, he₂⟩ := Set.mem_vadd_set.1 h2
  refine ⟨η₂ - η₁, by simpa [sub_eq_add_neg] using hH.add_mem _ hη₂ _ (hH.neg_mem _ hη₁),
    s₂ - s₁ - (τ₂ - τ₁), by linarith [hs₁.2, hs₂.1], by linarith [hs₁.1, hs₂.2], ?_⟩
  rw [vadd_eq_add] at he₁ he₂
  have : ((s₂ - s₁ - (τ₂ - τ₁) : ℝ) : AddCircle N) = (s₂ : AddCircle N) - s₁ + ((τ₁ - τ₂ : ℝ)) := by
    rw [← AddCircle.coe_sub, ← AddCircle.coe_add]; congr 1; ring
  rw [this]
  have e : η₁ + (s₁ : AddCircle N) = η₂ + s₂ := he₁.trans he₂.symm
  calc ((τ₁ - τ₂ : ℝ) : AddCircle N) = (η₂ + s₂) - (η₁ + s₁) + ((τ₁ - τ₂ : ℝ)) := by
        rw [e]; abel
    _ = η₂ - η₁ + ((s₂ : AddCircle N) - s₁ + ((τ₁ - τ₂ : ℝ))) := by abel

/-- multiplication by `k h` on a moved `[σ + τ; c]`, when `k τ ∈ η + e` -/
lemma mult_mem {H : Finset (AddCircle N)} (hH : IsFinSub H) (k : ℕ) {x : AddCircle N}
    {σ τ c e : ℝ} {η : AddCircle N} (hη : η ∈ H) (hτ : ((k * τ : ℝ) : AddCircle N) = η + e)
    (hx : x ∈ hset H (σ + τ) c) :
    (k * H.card) • x ∈ arc N (k * H.card * σ + H.card * e) (k * H.card * c) := by
  have h1 := nsmul_mem_arc k (hset_nsmul hH hx)
  rw [mul_comm k, mul_nsmul]
  have hc : ((k * (H.card * (σ + τ)) : ℝ) : AddCircle N) =
      ((k * H.card * σ + H.card * e : ℝ) : AddCircle N) := by
    rw [show (k : ℝ) * (H.card * (σ + τ)) = k * H.card * σ + H.card * (k * τ) by ring,
      AddCircle.coe_add, AddCircle.coe_add, ← nsmul_eq_mul (H.card) (k * τ),
      ← nsmul_eq_mul (H.card) e, AddCircle.coe_nsmul, AddCircle.coe_nsmul, hτ, smul_add,
      hH.card_nsmul hη, zero_add]
  rw [arc_eq_of_coe_eq hc] at h1
  convert h1 using 2; ring

lemma mult_mem0 {H : Finset (AddCircle N)} (hH : IsFinSub H) (k : ℕ) {x : AddCircle N}
    {σ c : ℝ} (hx : x ∈ hset H σ c) : (k * H.card) • x ∈ arc N (k * H.card * σ) (k * H.card * c) := by
  have h1 := nsmul_mem_arc k (hset_nsmul hH hx)
  rw [mul_comm k, mul_nsmul]
  convert h1 using 2 <;> ring

/-- two arcs, the second shifted forward -/
lemma two_arcs_pos {x : AddCircle N} {σ E ℓ₁ ℓ₂ : ℝ} (hE : 0 ≤ E)
    (h : x ∈ arc N σ ℓ₁ ∨ x ∈ arc N (σ + E) ℓ₂) : x ∈ arc N σ (max ℓ₁ (E + ℓ₂)) := by
  rcases h with h | h
  · exact arc_mono_len (le_max_left _ _) h
  · exact arc_mono_len (le_max_right _ _) (arc_shift_sub hE h)

/-- two arcs, the second shifted backward -/
lemma two_arcs_neg {x : AddCircle N} {σ E ℓ₁ ℓ₂ : ℝ} (hE : E < 0)
    (h : x ∈ arc N σ ℓ₁ ∨ x ∈ arc N (σ + E) ℓ₂) : x ∈ arc N (σ + E) (max (ℓ₁ - E) ℓ₂) := by
  rcases h with h | h
  · refine arc_mono_len (le_max_left _ _) ?_
    have := arc_shift_sub (N := N) (σ := σ + E) (e := -E) (ℓ := ℓ₁) (by linarith)
    rw [show σ + E + -E = σ by ring, show -E + ℓ₁ = ℓ₁ - E by ring] at this
    exact this h
  · exact arc_mono_len (le_max_right _ _) h

/-- two arcs with the second shift in `[−ℓ₂', ℓ₁']` lie in one arc of length `ℓ₁ + ℓ₂` -/
lemma two_arcs {x : AddCircle N} {σ E ℓ₁ ℓ₂ : ℝ} (h0 : 0 ≤ ℓ₁) (h0' : 0 ≤ ℓ₂)
    (hE1 : -ℓ₂ ≤ E) (hE2 : E ≤ ℓ₁) (h : x ∈ arc N σ ℓ₁ ∨ x ∈ arc N (σ + E) ℓ₂) :
    ∃ ρ : ℝ, (ρ = σ ∨ ρ = σ + E) ∧ x ∈ arc N ρ (ℓ₁ + ℓ₂) := by
  rcases le_or_gt 0 E with hE | hE
  · exact ⟨σ, Or.inl rfl, arc_mono_len (max_le (by linarith) (by linarith)) (two_arcs_pos hE h)⟩
  · exact ⟨σ + E, Or.inr rfl, arc_mono_len (max_le (by linarith) (by linarith)) (two_arcs_neg hE h)⟩

/-- two arcs of lengths `β, γ` lie in one arc of length `(N + β + γ) / 2` -/
lemma two_arcs_half {σ τ β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hβN : β ≤ N) (hγN : γ ≤ N) :
    ∃ ρ : ℝ, arc N σ β ∪ arc N τ γ ⊆ arc N ρ ((N + β + γ) / 2) := by
  have hNp : (0 : ℝ) < N := hN.out
  set τ' := toIcoMod hNp σ τ
  have hτ' : ((τ' : ℝ) : AddCircle N) = τ := coe_toIcoMod hNp σ τ
  have hmem := toIcoMod_mem_Ico hNp σ τ
  rw [← arc_eq_of_coe_eq hτ']
  set u := τ' - σ
  have hu0 : 0 ≤ u := by simp only [u]; linarith [hmem.1]
  have huN : u < N := by simp only [u]; linarith [hmem.2]
  by_cases hc : u + γ ≤ (N + β + γ) / 2
  · refine ⟨σ, Set.union_subset (arc_mono_len (by linarith)) ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact arc_mono_len (show u + γ ≤ _ from hc) ⟨y, ⟨by linarith [hy.1], by
      simp only [u] at *; linarith [hy.2]⟩, rfl⟩
  · push_neg at hc
    refine ⟨τ', Set.union_subset ?_ (arc_mono_len (by linarith))⟩
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨y + N, ⟨by simp only [u] at *; linarith [hy.1], by simp only [u] at *; linarith [hy.2]⟩,
      ?_⟩
    rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]

variable (Cs : Cells N)

namespace Cells

/-- the trace pair bound on `Cells`, for sets `KA`, `KB` and a multiplier -/
def PairBound (KA KB : Set (AddCircle N)) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ σ τ ℓ₁ ℓ₂ : ℝ, ℓ₁ + ℓ₂ < N →
    ¬ ((∀ x ∈ KA, k • x ∈ arc N σ ℓ₁) ∧ (∀ y ∈ KB, k • y ∈ arc N τ ℓ₂))

variable (hN4 : 4 < N)
include hN4

variable {Cs}

lemma in_one_univ {x : AddCircle N} {σ ℓ : ℝ} (hℓ : 0 ≤ ℓ) (h : x +ᵥ arc N σ ℓ ⊆ ⋃ q, Cs.Kq q) :
    ∃ q, x +ᵥ arc N σ ℓ ⊆ Cs.Kq q := by
  obtain ⟨q, -, hq⟩ := Cs.in_one hN4 Finset.univ x σ ℓ hℓ (fun w hw => by
    obtain ⟨q, hq⟩ := mem_iUnion.1 (h hw); exact mem_iUnion₂.2 ⟨q, Finset.mem_univ q, hq⟩)
  exact ⟨q, hq⟩

/-- the point of a moved arc inside a moved arc -/
lemma dom_of {H : Finset (AddCircle N)} (hH : IsFinSub H) {x η : AddCircle N} {σ ℓ τ g : ℝ}
    (hη : η ∈ H) (hℓ : 0 ≤ ℓ) (hg : g < N) (h : x +ᵥ arc N σ ℓ ⊆ η +ᵥ arc N τ g) :
    x ∈ hset H (τ - σ) (g - ℓ) := mem_hset_of_vadd_subset hN.out hH hη hℓ hg h

variable {H : Finset (AddCircle N)} {x0 y0 t d : ℝ}

lemma Form1.colors (F : Cs.Form1 H x0 y0 t d) (q : Fin Cs.l) :
    ∃ η ∈ H, Cs.Kq q = η +ᵥ arc N (x0 + y0) (Cs.a + Cs.b) ∨
      Cs.Kq q = η +ᵥ arc N (x0 + y0 + t) (Cs.a + Cs.b - d) := by
  obtain ⟨r, c, rfl, hW⟩ := Cs.exists_pos_cell q
  rw [← Cs.cell_eq hN4 r c hW]
  obtain ⟨η1, hη1, hI⟩ := F.rows r
  obtain ⟨η2, hη2, hJ | hJ⟩ := F.cols c
  · refine ⟨η1 + η2, F.hH.add_mem _ hη1 _ hη2, Or.inl ?_⟩
    rw [hI, hJ, vadd_arc_add_vadd_arc _ _ (a_pos hN4).le (b_pos hN4).le]
  · refine ⟨η1 + η2, F.hH.add_mem _ hη1 _ hη2, Or.inr ?_⟩
    rw [hI, hJ, vadd_arc_add_vadd_arc _ _ (a_pos hN4).le (by linarith [F.db])]
    congr 2 <;> ring

/-- **the first form is impossible** -/
theorem Form1.false (F : Cs.Form1 H x0 y0 t d) (hW : ¬ Cs.Alt1) {KA KB : Set (AddCircle N)}
    (hKA : ∀ x ∈ KA, ∀ c, x +ᵥ Cs.Jc c ⊆ ⋃ q, Cs.Kq q)
    (hKB : ∀ y ∈ KB, ∀ r, y +ᵥ Cs.Ir r ⊆ ⋃ q, Cs.Kq q) (hTP : PairBound KA KB) : False := by
  have hNp : (0 : ℝ) < N := hN.out
  have ha0 := (a_pos hN4 (Cs := Cs))
  have hb0 := (b_pos hN4 (Cs := Cs))
  have ha1 := a_le hN4 (Cs := Cs)
  have hb1 := b_le hN4 (Cs := Cs)
  have hd0 := F.d0
  have hdb := F.db
  have hha := F.meas_a
  have hhb := F.meas_b
  have hhpos : 0 < H.card := Finset.card_pos.2 ⟨0, F.hH.zero_mem⟩
  have hh : (0 : ℝ) < H.card := by exact_mod_cast hhpos
  obtain ⟨r0, hI0⟩ := F.row0
  obtain ⟨c0, hJ0⟩ := F.col0
  obtain ⟨c1, hJ1⟩ := F.col1
  -- the traces of the first set lie in `[x₀; a]`
  have hA : ∀ x ∈ KA, x ∈ hset H x0 Cs.a := by
    intro x hx
    by_contra hxA
    have k0 := hKA x hx c0
    rw [hJ0] at k0
    obtain ⟨q, hq⟩ := in_one_univ hN4 hb0.le k0
    obtain ⟨η, hη, he | he⟩ := F.colors hN4 q <;> rw [he] at hq
    · have := dom_of hN4 F.hH hη hb0.le (by linarith) hq
      rw [show x0 + y0 - y0 = x0 by ring, show Cs.a + Cs.b - Cs.b = Cs.a by ring] at this
      exact hxA this
    have m1 := dom_of hN4 F.hH hη hb0.le (by linarith) hq
    rw [show x0 + y0 + t - y0 = x0 + t by ring,
      show Cs.a + Cs.b - d - Cs.b = Cs.a - d by ring] at m1
    have k1 := hKA x hx c1
    rw [hJ1] at k1
    obtain ⟨q', hq'⟩ := in_one_univ hN4 (by linarith) k1
    obtain ⟨η', hη', he' | he'⟩ := F.colors hN4 q' <;> rw [he'] at hq'
    swap
    · have := dom_of hN4 F.hH hη' (by linarith) (by linarith) hq'
      rw [show x0 + y0 + t - (y0 + t) = x0 by ring,
        show Cs.a + Cs.b - d - (Cs.b - d) = Cs.a by ring] at this
      exact hxA this
    have m2 := dom_of hN4 F.hH hη' (by linarith) (by linarith) hq'
    rw [show x0 + y0 - (y0 + t) = x0 + -t by ring,
      show Cs.a + Cs.b - (Cs.b - d) = Cs.a + d by ring] at m2
    obtain ⟨η₂, hη₂, e, he1, he2, h2t⟩ := shift_of_two F.hH m1 m2
    rw [show t - -t = ((2 : ℕ) : ℝ) * t by push_cast; ring] at h2t
    -- then `2h` puts everything in arcs of length two
    apply hW
    have hE1 : -(H.card * (Cs.a - d)) ≤ H.card * e := by nlinarith
    have hE2 : H.card * e ≤ H.card * (Cs.a + d) := by nlinarith
    have rowsOK : ∀ r, ∀ x ∈ Cs.Ir r, (2 * H.card) • x ∈ arc N ((2 : ℕ) * H.card * x0) 2 := by
      intro r x hx
      obtain ⟨η, hη, he⟩ := F.rows r
      rw [he] at hx
      exact arc_mono_len (by push_cast; nlinarith) (mult_mem0 F.hH 2 (vadd_arc_sub_hset hη _ _ hx))
    have colm : ∀ c, ∀ y ∈ Cs.Jc c, (2 * H.card) • y ∈ arc N ((2 : ℕ) * H.card * y0)
        ((2 : ℕ) * H.card * Cs.b) ∨ (2 * H.card) • y ∈ arc N ((2 : ℕ) * H.card * y0 + H.card * e)
        ((2 : ℕ) * H.card * (Cs.b - d)) := by
      intro c y hy
      obtain ⟨η, hη, he | he⟩ := F.cols c <;> rw [he] at hy
      · exact Or.inl (mult_mem0 F.hH 2 (vadd_arc_sub_hset hη _ _ hy))
      · exact Or.inr (mult_mem F.hH 2 hη₂ h2t (vadd_arc_sub_hset hη _ _ hy))
    rcases le_or_gt 0 ((H.card : ℝ) * e) with hE | hE
    · refine ⟨2 * H.card, by omega, _, ((2 : ℕ) * H.card * y0 : ℝ), rowsOK, fun c y hy => ?_⟩
      exact arc_mono_len (max_le (by push_cast; nlinarith) (by push_cast; nlinarith))
        (two_arcs_pos hE (colm c y hy))
    · refine ⟨2 * H.card, by omega, _, ((2 : ℕ) * H.card * y0 + H.card * e : ℝ), rowsOK,
        fun c y hy => ?_⟩
      exact arc_mono_len (max_le (by push_cast; nlinarith) (by push_cast; nlinarith))
        (two_arcs_neg hE (colm c y hy))
  -- the traces of the second set lie in `[y₀; b] ∪ [y₀ + t; b − d]`
  have hB : ∀ y ∈ KB, y ∈ hset H y0 Cs.b ∨ y ∈ hset H (y0 + t) (Cs.b - d) := by
    intro y hy
    have k0 := hKB y hy r0
    rw [hI0] at k0
    obtain ⟨q, hq⟩ := in_one_univ hN4 ha0.le k0
    obtain ⟨η, hη, he | he⟩ := F.colors hN4 q <;> rw [he] at hq
    · have := dom_of hN4 F.hH hη ha0.le (by linarith) hq
      rw [show x0 + y0 - x0 = y0 by ring, show Cs.a + Cs.b - Cs.a = Cs.b by ring] at this
      exact Or.inl this
    · have := dom_of hN4 F.hH hη ha0.le (by linarith) hq
      rw [show x0 + y0 + t - x0 = y0 + t by ring,
        show Cs.a + Cs.b - d - Cs.a = Cs.b - d by ring] at this
      exact Or.inr this
  -- the pair bound at the multiplier `h`
  obtain ⟨ρ, hρ⟩ := two_arcs_half (N := N) (σ := H.card * y0) (τ := H.card * (y0 + t))
    (by positivity : (0 : ℝ) ≤ H.card * Cs.b) (by nlinarith : (0 : ℝ) ≤ H.card * (Cs.b - d))
    (by nlinarith) (by nlinarith)
  refine hTP H.card hhpos (H.card * x0) ρ (H.card * Cs.a)
    ((N + H.card * Cs.b + H.card * (Cs.b - d)) / 2) (by linarith) ⟨fun x hx => ?_, fun y hy => ?_⟩
  · exact hset_nsmul F.hH (hA x hx)
  · rcases hB y hy with h | h
    · exact hρ (Or.inl (hset_nsmul F.hH h))
    · exact hρ (Or.inr (hset_nsmul F.hH h))

end Cells

lemma len_nonneg_of_mem {H : Finset (AddCircle N)} {x : AddCircle N} {σ c : ℝ}
    (h : x ∈ hset H σ c) : 0 ≤ c := by
  obtain ⟨η, -, h⟩ := mem_iUnion₂.1 h
  obtain ⟨_, ⟨y, hy, rfl⟩, -⟩ := Set.mem_vadd_set.1 h
  linarith [hy.1, hy.2]

namespace Cells

variable (hN4 : 4 < N)
include hN4

variable {Cs} {H : Finset (AddCircle N)} {x0 y0 t d : ℝ}

lemma Form2.colors (F : Cs.Form2 H x0 y0 t d) (q : Fin Cs.l) :
    ∃ η ∈ H, Cs.Kq q = η +ᵥ arc N (x0 + y0) (Cs.a + Cs.b) ∨
      Cs.Kq q = η +ᵥ arc N (x0 + y0 + t) (Cs.a + Cs.b - d) ∨
      Cs.Kq q = η +ᵥ arc N (x0 + y0 + 2 * t) (Cs.a + Cs.b - 2 * d) := by
  obtain ⟨r, c, rfl, hW⟩ := Cs.exists_pos_cell q
  rw [← Cs.cell_eq hN4 r c hW]
  have ha := (a_pos hN4 (Cs := Cs)).le
  have hb := (b_pos hN4 (Cs := Cs)).le
  have had : 0 ≤ Cs.a - d := by linarith [F.da]
  have hbd : 0 ≤ Cs.b - d := by linarith [F.db]
  obtain ⟨η1, hη1, hI | hI⟩ := F.rows r <;> obtain ⟨η2, hη2, hJ | hJ⟩ := F.cols c <;>
    refine ⟨η1 + η2, F.hH.add_mem _ hη1 _ hη2, ?_⟩ <;> rw [hI, hJ]
  · left; rw [vadd_arc_add_vadd_arc _ _ ha hb]
  · right; left; rw [vadd_arc_add_vadd_arc _ _ ha hbd]; congr 2 <;> ring
  · right; left; rw [vadd_arc_add_vadd_arc _ _ had hb]; congr 2 <;> ring
  · right; right; rw [vadd_arc_add_vadd_arc _ _ had hbd]; congr 2 <;> ring

/-- **the second form is impossible** -/
theorem Form2.false (F : Cs.Form2 H x0 y0 t d) (hW : ¬ Cs.Alt1) {KA KB : Set (AddCircle N)}
    (hKA : ∀ x ∈ KA, ∀ c, x +ᵥ Cs.Jc c ⊆ ⋃ q, Cs.Kq q)
    (hKB : ∀ y ∈ KB, ∀ r, y +ᵥ Cs.Ir r ⊆ ⋃ q, Cs.Kq q) (hTP : PairBound KA KB) : False := by
  have hNp : (0 : ℝ) < N := hN.out
  have ha0 := (a_pos hN4 (Cs := Cs))
  have ha1 := a_le hN4 (Cs := Cs)
  have hb1 := b_le hN4 (Cs := Cs)
  have hd0 := F.d0
  have hda := F.da
  have hdb := F.db
  have hhpos : 0 < H.card := Finset.card_pos.2 ⟨0, F.hH.zero_mem⟩
  have hh : (0 : ℝ) < H.card := by exact_mod_cast hhpos
  -- `a = b`
  have hab : Cs.b = Cs.a := by
    have h1 := F.meas_a
    have h2 := F.meas_b
    have : (H.card : ℝ) * (2 * Cs.b) = H.card * (2 * Cs.a) := by linarith
    have := mul_left_cancel₀ hh.ne' this
    linarith
  have hT : Cs.a + Cs.b < N := by linarith
  obtain ⟨r0, hI0⟩ := F.row0
  obtain ⟨r1, hI1⟩ := F.row1
  obtain ⟨c0, hJ0⟩ := F.col0
  obtain ⟨c1, hJ1⟩ := F.col1
  have hA1 := F.meas_a
  -- the multiplier `3h` when `3t ∈ H + [−(a − 2d), a + d]`
  have alt3 : ∀ {η : AddCircle N} {e : ℝ}, η ∈ H → 0 ≤ Cs.a - 2 * d → -(Cs.a - 2 * d) ≤ e →
      e ≤ Cs.a + d → ((((3 : ℕ) : ℝ) * t : ℝ) : AddCircle N) = η + e → False := by
    intro η e hη h2d he1 he2 h3t
    apply hW
    have hE1 : -(H.card * (Cs.a - 2 * d)) ≤ H.card * e := by nlinarith
    have hE2 : H.card * e ≤ H.card * (Cs.a + d) := by nlinarith
    have hAd : H.card * (2 * d) ≤ H.card * Cs.a := by nlinarith
    have hdd : (0 : ℝ) ≤ H.card * d := by positivity
    have fam : ∀ (σ : ℝ) (z : AddCircle N), (z ∈ hset H σ Cs.a ∨ z ∈ hset H (σ + t) (Cs.a - d)) →
        (3 * H.card) • z ∈ arc N ((3 : ℕ) * H.card * σ) ((3 : ℕ) * H.card * Cs.a) ∨
        (3 * H.card) • z ∈ arc N ((3 : ℕ) * H.card * σ + H.card * e)
          ((3 : ℕ) * H.card * (Cs.a - d)) := by
      intro σ z hz
      rcases hz with hz | hz
      · exact Or.inl (mult_mem0 F.hH 3 hz)
      · exact Or.inr (mult_mem F.hH 3 hη h3t hz)
    have rowF : ∀ r, ∀ x ∈ Cs.Ir r, x ∈ hset H x0 Cs.a ∨ x ∈ hset H (x0 + t) (Cs.a - d) := by
      intro r x hx
      obtain ⟨η, hη, he | he⟩ := F.rows r <;> rw [he] at hx
      · exact Or.inl (vadd_arc_sub_hset hη _ _ hx)
      · exact Or.inr (vadd_arc_sub_hset hη _ _ hx)
    have colF : ∀ c, ∀ y ∈ Cs.Jc c, y ∈ hset H y0 Cs.a ∨ y ∈ hset H (y0 + t) (Cs.a - d) := by
      intro c y hy
      obtain ⟨η, hη, he | he⟩ := F.cols c <;> rw [he, hab] at hy
      · exact Or.inl (vadd_arc_sub_hset hη _ _ hy)
      · exact Or.inr (vadd_arc_sub_hset hη _ _ hy)
    rcases le_or_gt 0 ((H.card : ℝ) * e) with hE | hE
    · refine ⟨3 * H.card, by omega, ((3 : ℕ) * H.card * x0 : ℝ), ((3 : ℕ) * H.card * y0 : ℝ),
        fun r x hx => ?_, fun c y hy => ?_⟩
      · exact arc_mono_len (max_le (by push_cast; nlinarith) (by push_cast; nlinarith))
          (two_arcs_pos hE (fam _ _ (rowF r x hx)))
      · exact arc_mono_len (max_le (by push_cast; nlinarith) (by push_cast; nlinarith))
          (two_arcs_pos hE (fam _ _ (colF c y hy)))
    · refine ⟨3 * H.card, by omega, ((3 : ℕ) * H.card * x0 + H.card * e : ℝ),
        ((3 : ℕ) * H.card * y0 + H.card * e : ℝ), fun r x hx => ?_, fun c y hy => ?_⟩
      · exact arc_mono_len (max_le (by push_cast; nlinarith) (by push_cast; nlinarith))
          (two_arcs_neg hE (fam _ _ (rowF r x hx)))
      · exact arc_mono_len (max_le (by push_cast; nlinarith) (by push_cast; nlinarith))
          (two_arcs_neg hE (fam _ _ (colF c y hy)))
  -- the traces of the first set lie in `[x₀; a] ∪ [x₀ + t; a − d]`
  have hA : ∀ x ∈ KA, x ∈ hset H x0 Cs.a ∨ x ∈ hset H (x0 + t) (Cs.a - d) := by
    intro x hx
    by_contra hxA
    push_neg at hxA
    have k0 := hKA x hx c0
    rw [hJ0] at k0
    obtain ⟨q, hq⟩ := in_one_univ hN4 (by linarith) k0
    obtain ⟨η, hη, he | he | he⟩ := F.colors hN4 q <;> rw [he] at hq
    · have := dom_of hN4 F.hH hη (by linarith) (by linarith) hq
      rw [show x0 + y0 - y0 = x0 by ring, show Cs.a + Cs.b - Cs.b = Cs.a by ring] at this
      exact hxA.1 this
    · have := dom_of hN4 F.hH hη (by linarith) (by linarith) hq
      rw [show x0 + y0 + t - y0 = x0 + t by ring,
        show Cs.a + Cs.b - d - Cs.b = Cs.a - d by ring] at this
      exact hxA.2 this
    have m1 := dom_of hN4 F.hH hη (by linarith) (by linarith) hq
    rw [show x0 + y0 + 2 * t - y0 = x0 + 2 * t by ring,
      show Cs.a + Cs.b - 2 * d - Cs.b = Cs.a - 2 * d by ring] at m1
    have k1 := hKA x hx c1
    rw [hJ1] at k1
    obtain ⟨q', hq'⟩ := in_one_univ hN4 (by linarith) k1
    obtain ⟨η', hη', he' | he' | he'⟩ := F.colors hN4 q' <;> rw [he'] at hq'
    · have m2 := dom_of hN4 F.hH hη' (by linarith) (by linarith) hq'
      rw [show x0 + y0 - (y0 + t) = x0 + -t by ring,
        show Cs.a + Cs.b - (Cs.b - d) = Cs.a + d by ring] at m2
      obtain ⟨η₃, hη₃, e, he1, he2, h3t⟩ := shift_of_two F.hH m1 m2
      rw [show 2 * t - -t = ((3 : ℕ) : ℝ) * t by push_cast; ring] at h3t
      exact alt3 hη₃ (len_nonneg_of_mem m1) he1 he2 h3t
    · have := dom_of hN4 F.hH hη' (by linarith) (by linarith) hq'
      rw [show x0 + y0 + t - (y0 + t) = x0 by ring,
        show Cs.a + Cs.b - d - (Cs.b - d) = Cs.a by ring] at this
      exact hxA.1 this
    · have := dom_of hN4 F.hH hη' (by linarith) (by linarith) hq'
      rw [show x0 + y0 + 2 * t - (y0 + t) = x0 + t by ring,
        show Cs.a + Cs.b - 2 * d - (Cs.b - d) = Cs.a - d by ring] at this
      exact hxA.2 this
  -- the traces of the second set lie in `[y₀; a] ∪ [y₀ + t; a − d]`
  have hB : ∀ y ∈ KB, y ∈ hset H y0 Cs.a ∨ y ∈ hset H (y0 + t) (Cs.a - d) := by
    intro y hy
    by_contra hyB
    push_neg at hyB
    have k0 := hKB y hy r0
    rw [hI0] at k0
    obtain ⟨q, hq⟩ := in_one_univ hN4 (by linarith) k0
    obtain ⟨η, hη, he | he | he⟩ := F.colors hN4 q <;> rw [he] at hq
    · have := dom_of hN4 F.hH hη (by linarith) (by linarith) hq
      rw [show x0 + y0 - x0 = y0 by ring, show Cs.a + Cs.b - Cs.a = Cs.a by rw [hab]; ring] at this
      exact hyB.1 this
    · have := dom_of hN4 F.hH hη (by linarith) (by linarith) hq
      rw [show x0 + y0 + t - x0 = y0 + t by ring,
        show Cs.a + Cs.b - d - Cs.a = Cs.a - d by rw [hab]; ring] at this
      exact hyB.2 this
    have m1 := dom_of hN4 F.hH hη (by linarith) (by linarith) hq
    rw [show x0 + y0 + 2 * t - x0 = y0 + 2 * t by ring,
      show Cs.a + Cs.b - 2 * d - Cs.a = Cs.a - 2 * d by rw [hab]; ring] at m1
    have k1 := hKB y hy r1
    rw [hI1] at k1
    obtain ⟨q', hq'⟩ := in_one_univ hN4 (by linarith) k1
    obtain ⟨η', hη', he' | he' | he'⟩ := F.colors hN4 q' <;> rw [he'] at hq'
    · have m2 := dom_of hN4 F.hH hη' (by linarith) (by linarith) hq'
      rw [show x0 + y0 - (x0 + t) = y0 + -t by ring,
        show Cs.a + Cs.b - (Cs.a - d) = Cs.a + d by rw [hab]; ring] at m2
      obtain ⟨η₃, hη₃, e, he1, he2, h3t⟩ := shift_of_two F.hH m1 m2
      rw [show 2 * t - -t = ((3 : ℕ) : ℝ) * t by push_cast; ring] at h3t
      exact alt3 hη₃ (len_nonneg_of_mem m1) he1 he2 h3t
    · have := dom_of hN4 F.hH hη' (by linarith) (by linarith) hq'
      rw [show x0 + y0 + t - (x0 + t) = y0 by ring,
        show Cs.a + Cs.b - d - (Cs.a - d) = Cs.a by rw [hab]; ring] at this
      exact hyB.1 this
    · have := dom_of hN4 F.hH hη' (by linarith) (by linarith) hq'
      rw [show x0 + y0 + 2 * t - (x0 + t) = y0 + t by ring,
        show Cs.a + Cs.b - 2 * d - (Cs.a - d) = Cs.a - d by rw [hab]; ring] at this
      exact hyB.2 this
  -- the pair bound at `h`, or the multiplier `2h`
  set A := (H.card : ℝ) * Cs.a
  set B := (H.card : ℝ) * (Cs.a - d)
  have hB0 : 0 ≤ B := by positivity
  have hBA : B ≤ A := by simp only [A, B]; nlinarith
  set u := toIcoMod hNp 0 (H.card * t)
  have hu : ((u : ℝ) : AddCircle N) = ((H.card * t : ℝ) : AddCircle N) := coe_toIcoMod hNp 0 _
  have humem := toIcoMod_mem_Ico hNp 0 (H.card * t)
  have hu0 : 0 ≤ u := by linarith [humem.1]
  have huN : u < N := by linarith [humem.2]
  have img : ∀ (σ : ℝ) (z : AddCircle N), (z ∈ hset H σ Cs.a ∨ z ∈ hset H (σ + t) (Cs.a - d)) →
      H.card • z ∈ arc N (H.card * σ) A ∨ H.card • z ∈ arc N (H.card * σ + u) B := by
    intro σ z hz
    rcases hz with hz | hz
    · exact Or.inl (hset_nsmul F.hH hz)
    · refine Or.inr ?_
      have := hset_nsmul F.hH hz
      rwa [arc_eq_of_coe_eq (show ((H.card * (σ + t) : ℝ) : AddCircle N) = ((H.card * σ + u : ℝ))
        by rw [AddCircle.coe_add, hu, ← AddCircle.coe_add]; congr 1; ring)] at this
  by_cases c1' : u + B < N / 2
  · refine hTP H.card hhpos (H.card * x0) (H.card * y0) (max A (u + B)) (max A (u + B))
      (by have : max A (u + B) < N / 2 := max_lt (by linarith) c1'; linarith)
      ⟨fun x hx => two_arcs_pos hu0 (img _ _ (hA x hx)),
       fun y hy => two_arcs_pos hu0 (img _ _ (hB y hy))⟩
  by_cases c2' : N - u + A < N / 2
  · have shift : ∀ σ : ℝ, ∀ z : AddCircle N, (z ∈ arc N σ A ∨ z ∈ arc N (σ + u) B) →
        z ∈ arc N (σ + u) (max B (N - u + A)) := by
      intro σ z hz
      refine two_arcs_pos (by linarith) ?_
      rcases hz with hz | hz
      · right
        rwa [arc_eq_of_coe_eq (show ((σ + u + (N - u) : ℝ) : AddCircle N) = σ by
          rw [show σ + u + (N - u) = σ + N by ring, AddCircle.coe_add, AddCircle.coe_period,
            add_zero])]
      · exact Or.inl hz
    refine hTP H.card hhpos (H.card * x0 + u) (H.card * y0 + u) (max B (N - u + A))
      (max B (N - u + A))
      (by have : max B (N - u + A) < N / 2 := max_lt (by linarith) c2'; linarith)
      ⟨fun x hx => shift _ _ (img _ _ (hA x hx)), fun y hy => shift _ _ (img _ _ (hB y hy))⟩
  push_neg at c1' c2'
  -- then `2u ∈ N + [−2B, 2A]`: the multiplier `2h`
  apply hW
  set E := 2 * u - N
  have img2 : ∀ (σ : ℝ) (z : AddCircle N), (z ∈ hset H σ Cs.a ∨ z ∈ hset H (σ + t) (Cs.a - d)) →
      (2 * H.card) • z ∈ arc N ((2 : ℕ) * H.card * σ) (2 * A) ∨
      (2 * H.card) • z ∈ arc N ((2 : ℕ) * H.card * σ + E) (2 * B) := by
    intro σ z hz
    rw [mul_nsmul']
    rcases img σ z hz with h | h
    · left; have := nsmul_mem_arc 2 h; convert this using 2 <;> push_cast <;> ring
    · right; have := nsmul_mem_arc 2 h
      rw [arc_eq_of_coe_eq (show ((((2 : ℕ) : ℝ) * (H.card * σ + u) : ℝ) : AddCircle N) =
        (((2 : ℕ) * H.card * σ + E : ℝ)) by
          rw [show ((2 : ℕ) : ℝ) * (H.card * σ + u) = (2 : ℕ) * H.card * σ + E + N by
            simp only [E]; push_cast; ring, AddCircle.coe_add_period])] at this
      convert this using 2
  have rowF : ∀ r, ∀ x ∈ Cs.Ir r, x ∈ hset H x0 Cs.a ∨ x ∈ hset H (x0 + t) (Cs.a - d) := by
    intro r x hx
    obtain ⟨η, hη, he | he⟩ := F.rows r <;> rw [he] at hx
    · exact Or.inl (vadd_arc_sub_hset hη _ _ hx)
    · exact Or.inr (vadd_arc_sub_hset hη _ _ hx)
  have colF : ∀ c, ∀ y ∈ Cs.Jc c, y ∈ hset H y0 Cs.a ∨ y ∈ hset H (y0 + t) (Cs.a - d) := by
    intro c y hy
    obtain ⟨η, hη, he | he⟩ := F.cols c <;> rw [he, hab] at hy
    · exact Or.inl (vadd_arc_sub_hset hη _ _ hy)
    · exact Or.inr (vadd_arc_sub_hset hη _ _ hy)
  have hAB : A + B = 1 := hA1
  rcases le_or_gt 0 E with hE | hE
  · refine ⟨2 * H.card, by omega, ((2 : ℕ) * H.card * x0 : ℝ), ((2 : ℕ) * H.card * y0 : ℝ),
      fun r x hx => ?_, fun c y hy => ?_⟩
    · exact arc_mono_len (max_le (by linarith) (by linarith)) (two_arcs_pos hE (img2 _ _ (rowF r x hx)))
    · exact arc_mono_len (max_le (by linarith) (by linarith)) (two_arcs_pos hE (img2 _ _ (colF c y hy)))
  · refine ⟨2 * H.card, by omega, ((2 : ℕ) * H.card * x0 + E : ℝ), ((2 : ℕ) * H.card * y0 + E : ℝ),
      fun r x hx => ?_, fun c y hy => ?_⟩
    · exact arc_mono_len (max_le (by linarith) (by linarith)) (two_arcs_neg hE (img2 _ _ (rowF r x hx)))
    · exact arc_mono_len (max_le (by linarith) (by linarith)) (two_arcs_neg hE (img2 _ _ (colF c y hy)))

end Cells

namespace Cells

/-- rows and columns exchanged -/
def swap (Cs : Cells N) : Cells N where
  m := Cs.n
  n := Cs.m
  l := Cs.l
  sr := Cs.sc
  er := Cs.ec
  hr := Cs.hc
  sc := Cs.sr
  ec := Cs.er
  hc := Cs.hr
  z := Cs.z
  g := Cs.g
  gpos := Cs.gpos
  glt := Cs.glt
  gdis := Cs.gdis
  sumEq := by rw [add_comm]; exact Cs.sumEq
  col := fun c r => Cs.col r c
  cellSub := fun c r => by
    have := Cs.cellSub r c
    rwa [add_comm (Cs.sr r : ℝ), add_comm (Cs.er r - Cs.sr r)] at this
  W := fun c r => Cs.W r c
  W_nonneg := fun c r => Cs.W_nonneg r c
  P := Cs.Q
  Q := Cs.P
  rowSum := Cs.colSum
  colSum := Cs.rowSum
  colorSum := fun q => by rw [Finset.sum_comm]; exact Cs.colorSum q
  PQ := by linarith [Cs.PQ]
  oneQ := Cs.oneP
  oneP := Cs.oneQ
  fill := fun c r hW => by rw [add_comm]; exact Cs.fill r c hW
  lenr := Cs.lenc
  lenc := Cs.lenr

variable (hN4 : 4 < N)
include hN4

variable {Cs : Cells N}

theorem false_of_le (hPQ : Cs.Q ≤ Cs.P) (hW : ¬ Cs.Alt1) {KA KB : Set (AddCircle N)}
    (hKA : ∀ x ∈ KA, ∀ c, x +ᵥ Cs.Jc c ⊆ ⋃ q, Cs.Kq q)
    (hKB : ∀ y ∈ KB, ∀ r, y +ᵥ Cs.Ir r ⊆ ⋃ q, Cs.Kq q) (hTP : PairBound KA KB) : False := by
  rcases Cs.classify hN4 hPQ with h | ⟨H, x0, y0, t, d, h⟩ | ⟨H, x0, y0, t, d, h⟩
  · exact hW h
  · exact h.false hN4 hW hKA hKB hTP
  · exact h.false hN4 hW hKA hKB hTP

/-- **the equality case of Prop. strict is impossible** (on `Cells`, with (W) and the trace pair
bound) -/
theorem false_of (hW : ¬ Cs.Alt1) {KA KB : Set (AddCircle N)}
    (hKA : ∀ x ∈ KA, ∀ c, x +ᵥ Cs.Jc c ⊆ ⋃ q, Cs.Kq q)
    (hKB : ∀ y ∈ KB, ∀ r, y +ᵥ Cs.Ir r ⊆ ⋃ q, Cs.Kq q) (hTP : PairBound KA KB) : False := by
  rcases le_total Cs.Q Cs.P with hPQ | hPQ
  · exact false_of_le hN4 hPQ hW hKA hKB hTP
  · refine false_of_le (Cs := Cs.swap) hN4 hPQ ?_ hKB hKA ?_
    · rintro ⟨k, hk, σ, τ, h1, h2⟩; exact hW ⟨k, hk, τ, σ, h2, h1⟩
    · intro k hk σ τ ℓ₁ ℓ₂ hl ⟨h1, h2⟩
      exact hTP k hk τ σ ℓ₂ ℓ₁ (by linarith) ⟨h2, h1⟩

end Cells

end BridgePlan.Contact

/-! ### glue: Prop. strict for a circle model -/

namespace BridgePlan.Contact

open CirclePlan

variable {F : FailSeq}

/-- the trace pair bound for a circle model (Prop. 2.11(c) of the extremal failures, transferred:
blocks B1 `diam_pair` and B5 `character_transfer`); a named hypothesis -/
def TracePairBound (M : CircleModel F) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ σ τ ℓ₁ ℓ₂ : ℝ, ℓ₁ + ℓ₂ < M.N →
    ¬ ((∀ x ∈ M.K 0, k • x ∈ arc M.N σ ℓ₁) ∧ (∀ y ∈ M.K 1, k • y ∈ arc M.N τ ℓ₂))

/-- **6.4** with its two inputs as hypotheses: (W) above four, and the trace pair bound -/
theorem ratio_strict_above_four' (M : CircleModel F) (hα : M.α < 1 / 4)
    (hW : ∀ χ : Character M.L.G,
      ¬ (InWindow (χ.χ '' M.Cr.core 0) (2 * M.α) ∧ InWindow (χ.χ '' M.Cr.core 1) (2 * M.α)))
    (hTP : TracePairBound M) :
    (sumCount M : ℝ) / M.cnt 0 + (sumCount M : ℝ) / M.cnt 1 < 3 := by
  haveI : Fact (0 < M.N) := ⟨M.Npos⟩
  by_contra heq
  have hN4 := N_gt_four M hα
  obtain ⟨Cs, -, -, hA0, hA1, -, -⟩ := exists_cells M hα heq
  have hAB : M.A 0 + M.A 1 = ⋃ q, Cs.Kq q := by rw [← hA0, ← hA1]; exact Cs.sumEq
  have memA0 : ∀ r, Cs.Ir r ⊆ M.A 0 := fun r => by
    rw [← hA0]; exact subset_iUnion (fun k : Fin Cs.m => arc M.N (Cs.sr k) (Cs.er k - Cs.sr k)) r
  have memA1 : ∀ c, Cs.Jc c ⊆ M.A 1 := fun c => by
    rw [← hA1]; exact subset_iUnion (fun k : Fin Cs.n => arc M.N (Cs.sc k) (Cs.ec k - Cs.sc k)) c
  have hA0' : M.A 0 = ⋃ r, Cs.Ir r := hA0.symm
  have hA1' : M.A 1 = ⋃ c, Cs.Jc c := hA1.symm
  refine Cs.false_of hN4 ?_ (KA := M.K 0) (KB := M.K 1) ?_ ?_ ?_
  · rintro ⟨k, hk, σ, τ, h1, h2⟩
    have hlen : 2 / M.N = 2 * M.α := by
      have := M.hNα; field_simp [M.Npos.ne']; linarith
    apply hW (mulChar M k hk)
    refine ⟨?_, ?_⟩
    · rw [← hlen]; apply window_of_inArc; rw [← M.hA 0]
      refine ⟨σ, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [hA0'] at hx
      obtain ⟨r, hr⟩ := mem_iUnion.1 hx
      exact h1 r x hr
    · rw [← hlen]; apply window_of_inArc; rw [← M.hA 1]
      refine ⟨τ, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      rw [hA1'] at hy
      obtain ⟨c, hc⟩ := mem_iUnion.1 hy
      exact h2 c y hc
  · intro x hx c
    rintro _ ⟨w, hw, rfl⟩
    rw [← hAB, M.sumEq 0 1 2 (by decide) (by decide) (by decide),
      ← M.traceEq' 0 1 2 (by decide) (by decide) (by decide)]
    exact Set.add_mem_add hx (memA1 c hw)
  · intro y hy r
    rintro _ ⟨w, hw, rfl⟩
    rw [← hAB, M.sumEq 0 1 2 (by decide) (by decide) (by decide),
      ← M.traceEq' 1 0 2 (by decide) (by decide) (by decide)]
    exact Set.add_mem_add hy (memA0 r hw)
  · exact hTP

/-- **6.5** with 6.4 proved from (W) and the trace pair bound -/
theorem above_four'' (hC : CircleTheorem) (M : CircleModel F) (hα : M.α < 1 / 4)
    (hW : ∀ χ : Character M.L.G,
      ¬ (InWindow (χ.χ '' M.Cr.core 0) (2 * M.α) ∧ InWindow (χ.χ '' M.Cr.core 1) (2 * M.α)))
    (hTP : TracePairBound M) : False :=
  above_four_of_ratio hC M hα hW (ratio_strict_above_four' M hα hW hTP)

end BridgePlan.Contact
