import P.Bridge.Defs

/-!
# Block `HalfB`: SEAM's path bound (7) in the colour model

SEAM l.38–42. Positions `0, …, k`; `blue`, `red` sets of positions; the
**rule**: no red position equals a blue position plus an element of `H`. If `0` is blue, `k` red, and
`0 < v' < k` with `v' ∈ H`, then the open interval `(0, k)` contains at least
`2 |H ∩ [1, v']| − v'` blank positions (neither red nor blue).

Proof (SEAM l.40): for each `j ∈ [1, v']` the path `0 → j → j + v' → … → u_j → k`, `u_j` the last
vertex below `k` in the class of `j` modulo `v'`, has inner jumps `v' ∈ H`, first jump `j`, last jump
`k − u_j ∈ [1, v']`; interiors are disjoint; first and last jumps both permute `[1, v']`. A path whose
end jumps are both in `H` contains a blank (else colours propagate blue along `H`-jumps up to `k`).
All proved, no hypotheses.
-/

open Finset

namespace BridgePlan.HalfB.SeamPath

variable (k v' : ℕ)

/-- The last vertex below `k` in the class of `j` modulo `v'`, starting at `j`. -/
def u (j : ℕ) : ℕ := j + v' * ((k - 1 - j) / v')

theorem u_ge (j : ℕ) : j ≤ u k v' j := Nat.le_add_right _ _

theorem u_le (j : ℕ) (hj : j ≤ k - 1) : u k v' j ≤ k - 1 := by
  unfold u
  have : v' * ((k - 1 - j) / v') ≤ k - 1 - j := by
    rw [mul_comm]; exact Nat.div_mul_le_self _ _
  omega

theorem u_gt (j : ℕ) (hv : 0 < v') (hj : j ≤ k - 1) : k - 1 < u k v' j + v' := by
  unfold u
  have := Nat.lt_mul_div_succ (k - 1 - j) hv
  rw [Nat.mul_succ] at this
  omega

theorem u_mod (j : ℕ) : u k v' j % v' = j % v' := by
  unfold u; simp [Nat.add_mul_mod_self_left]

/-- Residues of `[1, v']` modulo `v'` are distinct. -/
theorem mod_inj {j j' : ℕ} (hv : 0 < v') (hj : j ∈ Icc 1 v') (hj' : j' ∈ Icc 1 v')
    (h : j % v' = j' % v') : j = j' := by
  simp only [mem_Icc] at hj hj'
  rcases Nat.lt_or_ge j v' with h1 | h1 <;> rcases Nat.lt_or_ge j' v' with h2 | h2
  · rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h
  · have : j' = v' := by omega
    subst this; rw [Nat.mod_self, Nat.mod_eq_of_lt h1] at h; omega
  · have : j = v' := by omega
    subst this; rw [Nat.mod_self, Nat.mod_eq_of_lt h2] at h; omega
  · omega

/-- The last jump `k − u_j` permutes `[1, v']`. -/
theorem lastJump_mem {j : ℕ} (hv : 0 < v') (hvk : v' < k) (hj : j ∈ Icc 1 v') :
    k - u k v' j ∈ Icc 1 v' := by
  simp only [mem_Icc] at hj ⊢
  have h1 := u_le k v' j (by omega)
  have h2 := u_gt k v' j hv (by omega)
  omega

theorem lastJump_inj {j j' : ℕ} (hv : 0 < v') (hvk : v' < k) (hj : j ∈ Icc 1 v')
    (hj' : j' ∈ Icc 1 v') (h : k - u k v' j = k - u k v' j') : j = j' := by
  have hj1 := hj; have hj1' := hj'
  simp only [mem_Icc] at hj1 hj1'
  have e1 := u_le k v' j (by omega)
  have e2 := u_le k v' j' (by omega)
  have : u k v' j = u k v' j' := by omega
  apply mod_inj v' hv hj hj'
  rw [← u_mod k v' j, ← u_mod k v' j', this]

variable (H blue red : Finset ℕ)

/-- A path whose first and last jumps lie in `H` contains a blank in the class of `j`. -/
theorem blank_on_path (hv : 0 < v') (hvH : v' ∈ H) (hvk : v' < k)
    (h0 : 0 ∈ blue) (hk : k ∈ red) (hrule : ∀ b ∈ blue, ∀ η ∈ H, b + η ∉ red)
    {j : ℕ} (hj : j ∈ Icc 1 v') (hjH : j ∈ H) (hlH : k - u k v' j ∈ H) :
    ∃ w ∈ Ioo 0 k, w % v' = j % v' ∧ w ∉ red ∧ w ∉ blue := by
  by_contra hno
  push Not at hno
  have hj1 := hj
  simp only [mem_Icc] at hj1
  have hule := u_le k v' j (by omega)
  -- colours propagate blue along the path
  have key : ∀ a : ℕ, j + v' * a ≤ u k v' j → j + v' * a ∈ blue := by
    intro a
    induction a with
    | zero =>
      intro hle
      simp only [mul_zero, add_zero] at hle ⊢
      have hc := hno j (by simp only [mem_Ioo]; omega) rfl
      by_cases hr : j ∈ red
      · have := hrule 0 h0 j hjH
        simp only [zero_add] at this
        exact absurd hr this
      · exact hc hr
    | succ a ih =>
      intro hle
      have hb := ih (by nlinarith)
      have e : j + v' * (a + 1) = (j + v' * a) + v' := by ring
      have hc := hno (j + v' * (a + 1)) (by simp only [mem_Ioo]; omega)
        (by simp [Nat.add_mul_mod_self_left])
      by_cases hr : j + v' * (a + 1) ∈ red
      · exact absurd (e ▸ hr) (hrule _ hb v' hvH)
      · exact hc hr
  have hu : u k v' j ∈ blue := key ((k - 1 - j) / v') le_rfl
  have := hrule _ hu _ hlH
  rw [Nat.add_sub_cancel' (by omega)] at this
  exact this hk

/-- **SEAM (7), path count**: at least `2 |H ∩ [1, v']| − v'` blanks in `(0, k)`. -/
theorem path_bound (hv : 0 < v') (hvH : v' ∈ H) (hvk : v' < k)
    (h0 : 0 ∈ blue) (hk : k ∈ red) (hrule : ∀ b ∈ blue, ∀ η ∈ H, b + η ∉ red) :
    2 * (((Icc 1 v').filter (· ∈ H)).card : ℤ) - v' ≤
      (((Ioo 0 k).filter (fun w => w ∉ red ∧ w ∉ blue)).card : ℤ) := by
  classical
  set A := (Icc 1 v').filter (· ∈ H) with hA
  set B := (Icc 1 v').filter (fun j => k - u k v' j ∈ H) with hB
  set blanks := (Ioo 0 k).filter (fun w => w ∉ red ∧ w ∉ blue)
  -- |B| = |A|
  have hBA : B.card = A.card := by
    have himg : B.image (fun j => k - u k v' j) = A := by
      ext y
      simp only [hA, hB, mem_image, mem_filter]
      constructor
      · rintro ⟨j, ⟨hj, hjH⟩, rfl⟩; exact ⟨lastJump_mem k v' hv hvk hj, hjH⟩
      · rintro ⟨hy, hyH⟩
        -- surjectivity by counting: the last-jump map is an injection of `[1, v']` into itself
        have hsurj : (Icc 1 v').image (fun j => k - u k v' j) = Icc 1 v' := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            obtain ⟨j, hj, rfl⟩ := mem_image.1 hz
            exact lastJump_mem k v' hv hvk hj
          · rw [card_image_of_injOn (fun a ha b hb h => lastJump_inj k v' hv hvk ha hb h)]
        rw [← hsurj] at hy
        obtain ⟨j, hj, hje⟩ := mem_image.1 hy
        exact ⟨j, ⟨hj, hje ▸ hyH⟩, hje⟩
    rw [← himg, card_image_of_injOn]
    intro a ha b hb h
    exact lastJump_inj k v' hv hvk (mem_filter.1 ha).1 (mem_filter.1 hb).1 h
  -- each good index has a blank in its class
  have hgood : ∀ j ∈ A ∩ B, ∃ w ∈ blanks, w % v' = j % v' := by
    intro j hj
    simp only [hA, hB, mem_inter, mem_filter] at hj
    obtain ⟨w, hw, hwm, hr, hb⟩ :=
      blank_on_path k v' H blue red hv hvH hvk h0 hk hrule hj.1.1 hj.1.2 hj.2.2
    exact ⟨w, mem_filter.2 ⟨hw, hr, hb⟩, hwm⟩
  choose! f hf hfm using hgood
  have hinj : Set.InjOn f (A ∩ B : Finset ℕ) := by
    intro a ha b hb h
    have ha' := ha; have hb' := hb
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, hA, mem_filter] at ha' hb'
    apply mod_inj v' hv ha'.1.1 hb'.1.1
    rw [← hfm a ha, ← hfm b hb, h]
  have hcard : (A ∩ B).card ≤ blanks.card :=
    card_le_card_of_injOn f (fun a ha => hf a ha) hinj
  have hunion : (A ∪ B).card ≤ v' := by
    calc (A ∪ B).card ≤ (Icc 1 v').card := card_le_card (union_subset (filter_subset _ _)
          (filter_subset _ _))
      _ = v' := by simp
  have hie := card_union_add_card_inter A B
  have : (2 * A.card : ℤ) - v' ≤ (A ∩ B).card := by
    have : (A ∪ B).card + (A ∩ B).card = A.card + B.card := hie
    omega
  calc (2 * (A.card : ℤ)) - v' ≤ (A ∩ B).card := this
    _ ≤ blanks.card := by exact_mod_cast hcard

/-- **SEAM (7)** in the source's form: with `d` bounding the blanks in `(0, k)`, `0 ∈ H` and any
`0 ≤ v < k`, `c = 2|H| − 2 − d ≤ v + 2 |H ∩ (v, ∞)|`. -/
theorem seam7 (h0H : 0 ∈ H) (h0 : 0 ∈ blue) (hk : k ∈ red)
    (hrule : ∀ b ∈ blue, ∀ η ∈ H, b + η ∉ red) (d : ℤ)
    (hd : (((Ioo 0 k).filter (fun w => w ∉ red ∧ w ∉ blue)).card : ℤ) ≤ d) (v : ℕ) (hvk : v < k) :
    2 * (H.card : ℤ) - 2 - d ≤ v + 2 * ((H.filter (v < ·)).card : ℤ) := by
  classical
  have hsplit : H.card = 1 + ((Icc 1 v).filter (· ∈ H)).card + (H.filter (v < ·)).card := by
    have e : H = {0} ∪ ((Icc 1 v).filter (· ∈ H)) ∪ H.filter (v < ·) := by
      ext y; simp only [mem_union, mem_singleton, mem_filter, mem_Icc]
      constructor
      · intro hy
        rcases Nat.eq_zero_or_pos y with h | h
        · exact Or.inl (Or.inl h)
        · by_cases hv : y ≤ v
          · exact Or.inl (Or.inr ⟨⟨h, hv⟩, hy⟩)
          · exact Or.inr ⟨hy, by omega⟩
      · rintro ((rfl | ⟨-, hy⟩) | ⟨hy, -⟩) <;> assumption
    conv_lhs => rw [e]
    rw [card_union_of_disjoint, card_union_of_disjoint]
    · simp
    · simp
    · rw [disjoint_union_left]; constructor
      · simp
      · refine Finset.disjoint_left.2 fun a h1 h2 => ?_
        simp only [mem_filter, mem_Icc] at h1 h2; omega
  have hblank0 : (0 : ℤ) ≤ d := le_trans (by positivity) hd
  by_cases hem : ((Icc 1 v).filter (· ∈ H)).Nonempty
  · set v' := ((Icc 1 v).filter (· ∈ H)).max' hem
    have hv'mem := max'_mem _ hem
    simp only [mem_filter, mem_Icc] at hv'mem
    have hsame : (Icc 1 v').filter (· ∈ H) = (Icc 1 v).filter (· ∈ H) := by
      ext y; simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, le_max' _ y (by simp only [mem_filter, mem_Icc]; exact ⟨⟨h1, h2⟩, h3⟩)⟩, h3⟩
    have := path_bound k v' H blue red (by omega) hv'mem.2 (by omega) h0 hk hrule
    rw [hsame] at this
    push_cast [hsplit]
    have : (v' : ℤ) ≤ v := by exact_mod_cast hv'mem.1.2
    linarith
  · rw [not_nonempty_iff_eq_empty] at hem
    rw [hem, card_empty] at hsplit
    push_cast [hsplit]
    linarith

end BridgePlan.HalfB.SeamPath
