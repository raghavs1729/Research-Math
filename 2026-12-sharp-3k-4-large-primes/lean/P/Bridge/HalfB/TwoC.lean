import P.Bridge.HalfB.TwoB

/-!
# Block `HalfB`: Lemma w8b-twosides, case `q > 0` — identities

w8b-s4.tex, Lemma w8b-twosides, "Case `q > 0`". With `u_V = |V ∩ [max(0, q − D_V), q]|`:
* `s_split`: `s_V = r_V + u_V`;
* `oC`: `Σ (β' + θ + λ + 2σ + 3P⁺ + u) = 3` (eq. w8b-oC);
* `factC`: if `P⁺_V = 0`, `|F_V| ≤ D_V + 1 − u_V` (no element of `F_V` above `D_V`, and none of the form
  `m_V + x`, `x ∈ V ∩ [q − D_V, q]`);
* `cover`: the integers `j ∈ [0, q]` with `j ∉ X` and `q − j ∉ Y` number `σ_Z`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB.Config

variable {p : ℕ} {K : Config p}

/-- `u_V = |V ∩ [max(0, q − D_V), q]|`. -/
def uu' (K : Config p) (V : Fin 3) : ℤ := ((K.S V).filter (fun x => max 0 (K.q - K.D V) ≤ x ∧ x ≤ K.q)).card

theorem uu'_nonneg (V : Fin 3) : 0 ≤ K.uu' V := by unfold uu'; positivity

theorem s_split (V : Fin 3) (hD : 0 ≤ K.D V) : K.s V = K.rr V + K.uu' V := by
  classical
  have hnn : ∀ x ∈ K.S V, 0 ≤ x := fun x hx => (mem_Icc.1 (K.sub V hx)).1
  unfold s rr uu'
  have hm : -K.m V - 1 = K.q - K.D V - 1 := by simp [m]
  rw [hm]
  have e : (K.S V).filter (fun v => v ≤ K.q) = (K.S V).filter (fun x => x ≤ K.q - K.D V - 1) ∪
      (K.S V).filter (fun x => max 0 (K.q - K.D V) ≤ x ∧ x ≤ K.q) := by
    ext x
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hx, hxq⟩
      by_cases h : x ≤ K.q - K.D V - 1
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, max_le (hnn x hx) (by omega), hxq⟩
    · rintro (⟨hx, h⟩ | ⟨hx, h1, h2⟩)
      · exact ⟨hx, by omega⟩
      · exact ⟨hx, h2⟩
  have hd : Disjoint ((K.S V).filter (fun x => x ≤ K.q - K.D V - 1))
      ((K.S V).filter (fun x => max 0 (K.q - K.D V) ≤ x ∧ x ≤ K.q)) := by
    rw [disjoint_left]; intro x h1 h2
    have := (mem_filter.1 h1).2; have := (mem_filter.1 h2).2.1
    have := le_max_right 0 (K.q - K.D V); omega
  rw [e, card_union_of_disjoint hd]; push_cast; ring

/-- **(w8b-oC)**. -/
theorem oC {n : ℤ} (hc : K.CutHyp n) (hD : ∀ V, 0 ≤ K.D V) :
    (K.bet n 0 + K.th n 0 + K.lam n 0 + 2 * K.sg 0 + 3 * K.Pp n 0 + K.uu' 0) +
    (K.bet n 1 + K.th n 1 + K.lam n 1 + 2 * K.sg 1 + 3 * K.Pp n 1 + K.uu' 1) +
    (K.bet n 2 + K.th n 2 + K.lam n 2 + 2 * K.sg 2 + 3 * K.Pp n 2 + K.uu' 2) = 3 := by
  have hB := oB hc.window
  have p0 := P_split hc 0; have p1 := P_split hc 1; have p2 := P_split hc 2
  have s0 := s_split (K := K) 0 (hD 0); have s1 := s_split (K := K) 1 (hD 1)
  have s2 := s_split (K := K) 2 (hD 2)
  simp only [sg, Ptot, j3, k3, Fin.isValue, Fin.reduceAdd] at *
  linarith

/-- **Fact C**: with `P⁺_V = 0`, `|F_V| ≤ D_V + 1 − u_V`. -/
theorem factC {n : ℤ} (hc : K.CutHyp n) (V : Fin 3) (hPp : K.Pp n V = 0) :
    ((K.FF n V).card : ℤ) ≤ K.D V + 1 - K.uu' V := by
  classical
  set U' := (K.S V).filter (fun x => max 0 (K.q - K.D V) ≤ x ∧ x ≤ K.q)
  have hhigh := FF_high_card hc V
  rw [hPp] at hhigh
  have hnone : ∀ s ∈ K.FF n V, s ≤ K.D V := by
    intro s hs
    by_contra h; push Not at h
    have : 0 < ((K.FF n V).filter (fun s' => K.D V < s')).card := card_pos.2 ⟨s, mem_filter.2 ⟨hs, h⟩⟩
    omega
  have hsub : K.FF n V ⊆ (Icc 0 (K.D V)) \ U'.image (fun x => K.m V + x) := by
    intro s hs
    refine mem_sdiff.2 ⟨mem_Icc.2 ⟨FF_nonneg hs, hnone s hs⟩, fun hU => ?_⟩
    obtain ⟨x, hx, e⟩ := mem_image.1 hU
    apply FF_hole hs
    rw [← e]; simpa using (mem_filter.1 hx).1
  have hUsub : U'.image (fun x => K.m V + x) ⊆ Icc 0 (K.D V) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
    have := le_max_left 0 (K.q - K.D V); have := le_max_right 0 (K.q - K.D V)
    have hm : K.m V = K.D V - K.q := rfl
    exact mem_Icc.2 ⟨by omega, by omega⟩
  have := card_le_card hsub
  rw [card_sdiff_of_subset hUsub, card_image_of_injective _ (add_right_injective _), Int.card_Icc] at this
  have hD0 : 0 ≤ K.D V := hc.D_nn V
  have e : ((K.D V + 1 - 0).toNat : ℤ) = K.D V + 1 := by rw [Int.toNat_of_nonneg (by omega)]; ring
  have hle : U'.card ≤ (K.D V + 1 - 0).toNat := by
    have := card_le_card hUsub
    rwa [card_image_of_injective _ (add_right_injective _), Int.card_Icc] at this
  unfold uu'
  have : ((K.FF n V).card : ℤ) ≤ (((K.D V + 1 - 0).toNat - U'.card : ℕ) : ℤ) := by exact_mod_cast this
  rw [Nat.cast_sub hle, e] at this
  exact this

/-- **Cover**: `#{j ∈ [0, q] : j ∉ X, q − j ∉ Y} = σ_Z`. -/
theorem cover (hq : 0 ≤ K.q) {X Y Z : Fin 3} (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z) :
    (((Icc 0 K.q).filter (fun j => j ∉ K.S X ∧ K.q - j ∉ K.S Y)).card : ℤ) = K.sg Z := by
  rw [filter_eq_JJ]
  rcases others hXY.symm hXZ hYZ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact K.card_JJ_sub_j hq Y
  · rw [h1, h2]; exact K.card_JJ_sub_k hq Y

end BridgePlan.HalfB.Config
