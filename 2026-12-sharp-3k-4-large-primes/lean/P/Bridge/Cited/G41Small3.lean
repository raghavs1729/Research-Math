import P.Bridge.Cited.G41S3a
import P.Bridge.Cited.G41Final
import P.Bridge.Cited.G41L411
import P.Bridge.Cited.G41L414
import P.Bridge.Cited.G41L415

/-!
# The case `|A| = 3` (source pp. 32–34): `Small3Stmt`

* `three_of`: a three-element set through two given points;
* `psi_mem_*`: the elements of `{a, a + d, a + α} + {b, b + d}` and of `A + A` are `ψ`-combinations;
* `three_three`: a `3 × 3` pair with `|A + B'| = 6` and `A` free of the excluded relations has `B' = t + A`
  (type VI);
* `typeVI_false`: `b₀ ∉ t + A` with two of `b₀ + A` in `t + (A + A)` is impossible;
* `small3 : Small3Stmt`: induction on `|B|`; Lemma 4.15 (`lem415`) gives a uniquely represented
  `a + b`; `ns_of_pair` on `(A, B ∖ b)`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

open Trio

set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem three_of {A : Finset G} (hA : A.card = 3) {x y : G} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) :
    ∃ z, z ≠ x ∧ z ≠ y ∧ A = {x, y, z} := by
  have h1 : ((A.erase x).erase y).card = 1 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hxy, hy⟩), card_erase_of_mem hx, hA]
  obtain ⟨z, hz⟩ := card_eq_one.1 h1
  have hzm : z ∈ (A.erase x).erase y := by rw [hz]; exact mem_singleton_self _
  obtain ⟨hzy, hzm'⟩ := mem_erase.1 hzm
  obtain ⟨hzx, hzA⟩ := mem_erase.1 hzm'
  refine ⟨z, hzx, hzy, ?_⟩
  symm; apply eq_of_subset_of_card_le
  · intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  · rw [hA, card_insert_of_notMem (by simp [hxy, Ne.symm hzx]), card_insert_of_notMem (by simp [Ne.symm hzy]),
      card_singleton]

theorem mem_AA {a d α y : G} (hy : y ∈ ({a, a + d, a + α} : Finset G) + {a, a + d, a + α}) :
    ∃ p ∈ L6, y = a + a + psi d α p := by
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hy
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact ⟨(0,0), by decide, by simp [psi]⟩
  · exact ⟨(1,0), by decide, by simp [psi]; abel⟩
  · exact ⟨(0,1), by decide, by simp [psi]; abel⟩
  · exact ⟨(1,0), by decide, by simp [psi]; abel⟩
  · exact ⟨(2,0), by decide, by simp [psi, two_zsmul]; abel⟩
  · exact ⟨(1,1), by decide, by simp [psi]; abel⟩
  · exact ⟨(0,1), by decide, by simp [psi]; abel⟩
  · exact ⟨(1,1), by decide, by simp [psi]; abel⟩
  · exact ⟨(0,2), by decide, by simp [psi, two_zsmul]; abel⟩

theorem mem_AU {a d α b y : G} (hy : y ∈ ({a, a + d, a + α} : Finset G) + {b, b + d}) :
    ∃ p ∈ L6, y = a + b + psi d α p := by
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hy
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl
  · exact ⟨(0,0), by decide, by simp [psi]⟩
  · exact ⟨(1,0), by decide, by simp [psi]; abel⟩
  · exact ⟨(1,0), by decide, by simp [psi]; abel⟩
  · exact ⟨(2,0), by decide, by simp [psi, two_zsmul]; abel⟩
  · exact ⟨(0,1), by decide, by simp [psi]; abel⟩
  · exact ⟨(1,1), by decide, by simp [psi]; abel⟩

theorem psi_good {d α : G} {p : ℤ × ℤ} (h : p ∈ [(0,0),(1,0),(0,1)]) :
    psi d α p = 0 ∨ psi d α p = d ∨ psi d α p = α := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp [psi]

theorem psi_good' {d α : G} {p : ℤ × ℤ} (h : p ∈ [(1,0),(2,0),(1,1)]) :
    psi d α p = d ∨ psi d α p = d + d ∨ psi d α p = α + d := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> simp [psi, two_zsmul, add_comm]

/-- `ψ` is injective on `L6`. -/
def injchk : Bool := L6.all fun p => L6.all fun q => p == q || Kl.contains (p - q) || Kl.contains (q - p)

theorem injchk_true : injchk = true := by decide

theorem psi_inj {d α : G} (hK : ∀ w ∈ Kl, psi d α w ≠ 0) {p q : ℤ × ℤ} (hp : p ∈ L6) (hq : q ∈ L6)
    (h : psi d α p = psi d α q) : p = q := by
  have h1 := injchk_true
  unfold injchk at h1
  rw [List.all_eq_true] at h1
  have h2 := h1 p hp
  rw [List.all_eq_true] at h2
  have h3 := h2 q hq
  simp only [Bool.or_eq_true, beq_iff_eq] at h3
  rcases h3 with (h3 | h3) | h3
  · exact h3
  · exact absurd (by rw [psi_sub, h, sub_self]) (hK _ (List.contains_iff_mem.1 h3))
  · exact absurd (by rw [psi_sub, h, sub_self]) (hK _ (List.contains_iff_mem.1 h3))

set_option maxHeartbeats 4000000 in
/-- **The `3 × 3` case**: `|A + B| = 6` with `B = {b, b + d, b + β}` forces `β = α`, i.e. `B = t + A`. -/
theorem three_three {A B : Finset G} {a d α b β : G} (hA : A = {a, a + d, a + α})
    (hB : B = {b, b + d, b + β}) (hβ0 : β ≠ 0) (hβd : β ≠ d) (hK : ∀ w ∈ Kl, psi d α w ≠ 0)
    (hc : (A + B).card = 6) : ∃ t : G, B = t +ᵥ A := by
  have hd : d ≠ 0 := fun h => hK (1,0) (by decide) (by simp [psi, h])
  have hα : α ≠ 0 := fun h => hK (0,1) (by decide) (by simp [psi, h])
  have hdα : d ≠ α := fun h => hK (-1,1) (by decide) (by simp [psi, h])
  set U := A + {b, b + d}
  have hbB : ({b, b + d} : Finset G) ⊆ B := by
    rw [hB]; intro z hz
    simp only [mem_insert, mem_singleton] at hz ⊢
    tauto
  have hUB : U ⊆ A + B := add_subset_add_left hbB
  -- `|U| ≥ 5`
  have hU5 : 5 ≤ U.card := by
    have hsub : ([(0,0),(1,0),(2,0),(0,1),(1,1)] : List (ℤ × ℤ)).toFinset.image
        (fun p => a + b + psi d α p) ⊆ U := by
      intro z hz
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hp
      change _ ∈ A + _
      rw [hA]
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact mem_add.2 ⟨a, by simp, b, by simp, by simp [psi]⟩
      · exact mem_add.2 ⟨a, by simp, b + d, by simp, by simp [psi]; abel⟩
      · exact mem_add.2 ⟨a + d, by simp, b + d, by simp, by simp [psi, two_zsmul]; abel⟩
      · exact mem_add.2 ⟨a + α, by simp, b, by simp, by simp [psi]; abel⟩
      · exact mem_add.2 ⟨a + α, by simp, b + d, by simp, by simp [psi]; abel⟩
    have := card_le_card hsub
    rw [card_image_of_injOn (fun p hp q hq h => psi_inj hK (by
        simp only [List.coe_toFinset, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
          or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide)
        (by simp only [List.coe_toFinset, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil,
          or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide)
        (add_left_cancel h))] at this
    exact le_trans (by decide) this
  -- at most one of `b + β + A` lies outside `U`
  have hout : ∀ x y : G, x ∈ A + B → y ∈ A + B → x ≠ y → x ∉ U → y ∉ U → False := by
    intro x y hx hy hxy hxU hyU
    have : ({x, y} : Finset G) ⊆ (A + B) \ U := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_sdiff.2 ⟨hx, hxU⟩
      · exact mem_sdiff.2 ⟨hy, hyU⟩
    have h1 := card_le_card this
    rw [card_insert_of_notMem (by simpa using hxy), card_singleton, card_sdiff_of_subset hUB] at h1
    omega
  have hm : ∀ u ∈ ({a, a + d, a + α} : Finset G), u + (b + β) ∈ A + B := fun u hu =>
    add_mem_add (by rw [hA]; exact hu) (by rw [hB]; simp)
  have n12 : a + (b + β) ≠ a + d + (b + β) := fun h => hd (add_eq_left.1 (add_right_cancel h).symm)
  have n13 : a + (b + β) ≠ a + α + (b + β) := fun h => hα (add_eq_left.1 (add_right_cancel h).symm)
  have n23 : a + d + (b + β) ≠ a + α + (b + β) := fun h => hdα (add_left_cancel (add_right_cancel h))
  set x1 := a + (b + β); set x2 := a + d + (b + β); set x3 := a + α + (b + β)
  have h1m : x1 ∈ A + B := hm a (by simp)
  have h2m : x2 ∈ A + B := hm (a + d) (by simp)
  have h3m : x3 ∈ A + B := hm (a + α) (by simp)
  have hmemU : ∀ x, x ∈ U → ∃ p ∈ L6, x = a + b + psi d α p := fun x hx => mem_AU (by rw [← hA]; exact hx)
  have conclude : β = α → ∃ t : G, B = t +ᵥ A := fun h => ⟨b - a, by
    rw [hB, hA, h]; ext z; simp only [mem_insert, mem_singleton, mem_vadd_finset, vadd_eq_add]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨a, by simp, by abel⟩
      · exact ⟨a + d, by simp, by abel⟩
      · exact ⟨a + α, by simp, by abel⟩
    · rintro ⟨w, hw, rfl⟩
      rcases hw with rfl | rfl | rfl
      · left; abel
      · right; left; abel
      · right; right; abel⟩
  have fromgood : ∀ p ∈ ([(0,0),(1,0),(0,1)] : List (ℤ × ℤ)), β = psi d α p → β = α := by
    intro p hp hβ
    rcases psi_good (d := d) (α := α) hp with h | h | h
    · exact absurd (hβ.trans h) hβ0
    · exact absurd (hβ.trans h) hβd
    · exact hβ.trans h
  have k12 : x1 ∈ U → x2 ∈ U → ∃ t : G, B = t +ᵥ A := by
    intro c1 c2
    obtain ⟨p, hp, ep⟩ := hmemU x1 c1
    obtain ⟨q, hq, eq⟩ := hmemU x2 c2
    have hβp : β = psi d α p := by
      have h' : a + b + β = a + b + psi d α p := by rw [← ep]; simp only [x1]; abel
      exact add_left_cancel h'
    refine conclude (fromgood p (consec hK chk_d hp hq ?_) hβp)
    rw [← hβp, show psi d α (1, 0) = d by simp [psi]]
    have h' : a + b + (β + d) = a + b + psi d α q := by rw [← eq]; simp only [x2]; abel
    exact add_left_cancel h'
  have k13 : x1 ∈ U → x3 ∈ U → ∃ t : G, B = t +ᵥ A := by
    intro c1 c3
    obtain ⟨p, hp, ep⟩ := hmemU x1 c1
    obtain ⟨q, hq, eq⟩ := hmemU x3 c3
    have hβp : β = psi d α p := by
      have h' : a + b + β = a + b + psi d α p := by rw [← ep]; simp only [x1]; abel
      exact add_left_cancel h'
    refine conclude (fromgood p (consec hK chk_a hp hq ?_) hβp)
    rw [← hβp, show psi d α (0, 1) = α by simp [psi]]
    have h' : a + b + (β + α) = a + b + psi d α q := by rw [← eq]; simp only [x3]; abel
    exact add_left_cancel h'
  have k23 : x2 ∈ U → x3 ∈ U → ∃ t : G, B = t +ᵥ A := by
    intro c2 c3
    obtain ⟨p, hp, ep⟩ := hmemU x2 c2
    obtain ⟨q, hq, eq⟩ := hmemU x3 c3
    have hβp : β + d = psi d α p := by
      have h' : a + b + (β + d) = a + b + psi d α p := by rw [← ep]; simp only [x2]; abel
      exact add_left_cancel h'
    have hg := consec hK chk_ad hp hq (by
      rw [← hβp, show psi d α (-1, 1) = -d + α by simp [psi]]
      have h' : a + b + (β + d + (-d + α)) = a + b + psi d α q := by rw [← eq]; simp only [x3]; abel
      exact add_left_cancel h')
    refine conclude ?_
    rcases psi_good' (d := d) (α := α) hg with h | h | h
    · exact absurd (by have h2 := hβp.trans h; exact add_eq_right.1 h2) hβ0
    · exact absurd (add_right_cancel (hβp.trans h)) hβd
    · exact add_right_cancel (hβp.trans h)
  by_cases c1 : x1 ∈ U
  · by_cases c2 : x2 ∈ U
    · exact k12 c1 c2
    · by_cases c3 : x3 ∈ U
      · exact k13 c1 c3
      · exact (hout _ _ h2m h3m n23 c2 c3).elim
  · by_cases c2 : x2 ∈ U
    · by_cases c3 : x3 ∈ U
      · exact k23 c2 c3
      · exact (hout _ _ h1m h3m n13 c1 c3).elim
    · exact (hout _ _ h1m h2m n12 c1 c2).elim

/-- Two of `y, y + d, y + α` among the `ψ`-combinations force `y ∈ {0, d, α}`. -/
theorem rel3 {d α y : G} (hK : ∀ w ∈ Kl, psi d α w ≠ 0) (P : G → Prop)
    (hP : ∀ z, P z → ∃ p ∈ L6, z = psi d α p)
    (h : (P y ∧ P (y + d)) ∨ (P y ∧ P (y + α)) ∨ (P (y + d) ∧ P (y + α))) :
    y = 0 ∨ y = d ∨ y = α := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨p, hp, rfl⟩ := hP _ h1
    obtain ⟨q, hq, eq⟩ := hP _ h2
    exact psi_good (consec hK chk_d hp hq (by rw [← eq]; simp [psi]))
  · obtain ⟨p, hp, rfl⟩ := hP _ h1
    obtain ⟨q, hq, eq⟩ := hP _ h2
    exact psi_good (consec hK chk_a hp hq (by rw [← eq]; simp [psi]))
  · obtain ⟨p, hp, ep⟩ := hP _ h1
    obtain ⟨q, hq, eq⟩ := hP _ h2
    have hg := consec hK chk_ad hp hq (by
      rw [← ep, ← eq, show psi d α (-1, 1) = -d + α by simp [psi]]; abel)
    rcases psi_good' (d := d) (α := α) hg with h | h | h
    · left; have := ep.trans h; exact add_eq_right.1 this
    · right; left; exact add_right_cancel (ep.trans h)
    · right; right; exact add_right_cancel (ep.trans h)

/-- **Type VI is impossible**: `b₀ ∉ t + A`, and all `x + b₀` with `x ≠ a₀` lie in `A + (t + A)`. -/
theorem typeVI_false {A B' : Finset G} {a d α t b0 a0 : G} (hA : A = {a, a + d, a + α})
    (hK : ∀ w ∈ Kl, psi d α w ≠ 0) (hB' : B' = t +ᵥ A) (hb : b0 ∉ B')
    (h : ∀ x ∈ A, x ≠ a0 → x + b0 ∈ A + B') : False := by
  have hd : d ≠ 0 := fun h => hK (1,0) (by decide) (by simp [psi, h])
  have hα : α ≠ 0 := fun h => hK (0,1) (by decide) (by simp [psi, h])
  have hdα : d ≠ α := fun h => hK (-1,1) (by decide) (by simp [psi, h])
  set P : G → Prop := fun z => a + a + t + z ∈ A + B'
  have hP : ∀ z, P z → ∃ p ∈ L6, z = psi d α p := by
    intro z hz
    obtain ⟨u, hu, v, hv, e⟩ := mem_add.1 hz
    rw [hB'] at hv
    obtain ⟨w, hw, rfl⟩ := mem_vadd_finset.1 hv
    have huw : u + w ∈ ({a, a + d, a + α} : Finset G) + {a, a + d, a + α} := by
      rw [← hA]; exact add_mem_add hu hw
    obtain ⟨p, hp, ep⟩ := mem_AA huw
    refine ⟨p, hp, ?_⟩
    have : a + a + t + z = a + a + t + psi d α p := by
      rw [← e, vadd_eq_add, show u + (t + w) = u + w + t by abel, ep]; abel
    exact add_left_cancel this
  set y := b0 - t - a
  have m : ∀ x c : G, x = a + c → x ∈ A → x ≠ a0 → P (y + c) := by
    intro x c hx hxA hx0
    have := h x hxA hx0
    show a + a + t + (y + c) ∈ A + B'
    rw [show a + a + t + (y + c) = x + b0 by rw [hx]; simp only [y]; abel]
    exact this
  have mA : ∀ c, a + c = a ∨ a + c = a + d ∨ a + c = a + α → a + c ∈ A := by
    intro c hc; rw [hA]; simp only [mem_insert, mem_singleton]; exact hc
  have m0 : a ≠ a0 → P y := fun h0 => by
    have := m a 0 (by simp) (by rw [hA]; simp) h0; simpa using this
  have m1 : a + d ≠ a0 → P (y + d) := fun h0 => m (a + d) d rfl (by rw [hA]; simp) h0
  have m2 : a + α ≠ a0 → P (y + α) := fun h0 => m (a + α) α rfl (by rw [hA]; simp) h0
  have hr := rel3 hK P hP (by
    by_cases e0 : a = a0
    · subst e0
      right; right
      exact ⟨m1 (fun h => hd (by simpa using h)), m2 (fun h => hα (by simpa using h))⟩
    · by_cases e1 : a + d = a0
      · subst e1
        right; left
        exact ⟨m0 e0, m2 (fun h => hdα (add_left_cancel h).symm)⟩
      · left; exact ⟨m0 e0, m1 e1⟩)
  apply hb
  rw [hB']
  refine mem_vadd_finset.2 ⟨a + y, ?_, ?_⟩
  · rw [hA]; simp only [mem_insert, mem_singleton]
    rcases hr with e | e | e <;> simp [e]
  · simp only [vadd_eq_add, y]; abel

/-- Lemma 4.15 without `0 ∈ A`. -/
theorem lem415' {A B : Finset G} {a : G} (ha : a ∈ A) (hA3 : A.card = 3) (hgen : Gen A)
    (hB : B.Nonempty) (h2 : ∀ c ∈ B + A, TwoRep B A c) :
    2 * (Fintype.card G - B.card) ≤ ((B + A).card - B.card) * ((B + A).card - B.card + 1) := by
  have eS : B + ((-a) +ᵥ A) = (-a) +ᵥ (B + A) := by
    ext z; simp only [mem_add, mem_vadd_finset, vadd_eq_add]
    constructor
    · rintro ⟨b, hb, _, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨b + x, ⟨b, hb, x, hx, rfl⟩, by abel⟩
    · rintro ⟨_, ⟨b, hb, x, hx, rfl⟩, rfl⟩; exact ⟨b, hb, -a + x, ⟨x, hx, rfl⟩, by abel⟩
  have := lem415 (A := (-a) +ᵥ A) (B := B) (mem_vadd_finset.2 ⟨a, ha, by simp⟩)
    (by rw [card_vadd_finset, hA3]) (by unfold Gen at *; rw [clo_vadd]; exact hgen) hB (by
      intro c hc
      rw [eS] at hc
      obtain ⟨c', hc', rfl⟩ := mem_vadd_finset.1 hc
      obtain ⟨a1, ha1, a2, ha2, h12, hb1, hb2⟩ := h2 c' hc'
      refine ⟨-a + a1, mem_vadd_finset.2 ⟨a1, ha1, rfl⟩, -a + a2, mem_vadd_finset.2 ⟨a2, ha2, rfl⟩,
        fun e => h12 (add_left_cancel e), ?_, ?_⟩
      · rw [vadd_eq_add, show -a + c' - (-a + a1) = c' - a1 by abel]; exact hb1
      · rw [vadd_eq_add, show -a + c' - (-a + a2) = c' - a2 by abel]; exact hb2)
  rwa [eS, card_vadd_finset] at this

theorem ape_left {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) (h : Ape (A + B)) : Ape A := by
  intro g hg
  apply h g
  rw [mem_addStab' (hA.add hB)]
  intro s hs
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hs
  rw [show g + (x + y) = (g + x) + y by abel]
  exact add_mem_add ((mem_addStab' hA).1 hg x hx) hy

set_option maxHeartbeats 4000000 in
/-- **`3 × 3`, type VI excluded**: `Core A B'` with `|A| = |B'| = 3`, `A` not near-structured,
and `b₀ ∉ B'` with every `x + b₀` (`x ≠ a₀`) in `A + B'`, is impossible. -/
theorem three_false {A B' : Finset G} {b0 a0 : G} (hcore : Core A B') (hA3 : A.card = 3)
    (hB3 : B'.card = 3) (hns : ¬ NS A) (hb : b0 ∉ B') (h : ∀ x ∈ A, x ≠ a0 → x + b0 ∈ A + B') :
    False := by
  obtain ⟨hc, hap, -, -, hgA, hqA, -⟩ := hcore
  have hAn : A.Nonempty := card_pos.1 (by omega)
  have hBn : B'.Nonempty := card_pos.1 (by omega)
  have hapA := ape_left hAn hBn hap
  have hlt : (A + B').card < (A ×ˢ B').card := by rw [card_product, hc, hA3, hB3]; norm_num
  obtain ⟨p, hp, q, hq, hpq, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (f := fun z : G × G => z.1 + z.2) (fun z hz => by
      rw [mem_coe, mem_product] at hz; rw [mem_coe]; exact add_mem_add hz.1 hz.2)
  rw [mem_product] at hp hq
  try simp only at e
  have h1 : p.1 ≠ q.1 := fun h1 => hpq (Prod.ext h1 (by rw [h1] at e; exact add_left_cancel e))
  have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext (by rw [h2] at e; exact add_right_cancel e) h2)
  set a := q.1; set b := p.2
  set d := p.1 - q.1
  have hpa : p.1 = a + d := by simp only [d, a]; abel
  have hqb : q.2 = b + d := by
    have : q.2 = p.1 + p.2 - q.1 := by rw [e]; abel
    rw [this]; simp only [d, b]; abel
  obtain ⟨z, hz1, hz2, hAe⟩ := three_of hA3 hq.1 hp.1 (Ne.symm h1)
  obtain ⟨w, hw1, hw2, hBe⟩ := three_of hB3 hp.2 hq.2 h2
  set α := z - a; set β := w - b
  have hza : z = a + α := by simp only [α]; abel
  have hwb : w = b + β := by simp only [β]; abel
  rw [hpa, hza] at hAe
  rw [hqb, hwb] at hBe
  have hd : d ≠ 0 := fun h0 => h1 (by rw [hpa, h0, add_zero])
  have hα : α ≠ 0 := fun h0 => hz1 (by rw [hza, h0, add_zero])
  have hdα : d ≠ α := fun h0 => hz2 (by rw [hza, hpa, h0])
  have hβ0 : β ≠ 0 := fun h0 => hw1 (by rw [hwb, h0, add_zero])
  have hβd : β ≠ d := fun h0 => hw2 (by rw [hwb, hqb, h0])
  have hK := excl hAe hd hα hdα hgA hapA hns hqA
  obtain ⟨t, ht⟩ := three_three hAe hBe hβ0 hβd hK (by rw [hc, hA3, hB3])
  exact typeVI_false hAe hK ht hb h

set_option maxHeartbeats 8000000 in
theorem small3_aux [IsAddCyclic G] (n : ℕ) : ∀ (A B : Finset G), B.card = n → Core A B → A.card = 3 →
    4 ≤ B.card → 4 ≤ (A + B)ᶜ.card → E16 A B := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro A B hBn hcore hA3 hB4 hC4
  by_contra hn
  have hadm : Adm A B := ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨hnsA, -, -, -, -, hqS, -, hNUb⟩ := facts (lstar l411 l412 (l414 l410)) l410 hcore hadm hn
  obtain ⟨hc, hap, hnA, hnB, hgA, hqA, hdp⟩ := id hcore
  have hAn : A.Nonempty := card_pos.1 (by omega)
  have hBne : B.Nonempty := card_pos.1 (by omega)
  have hCc : (A + B)ᶜ.card = Fintype.card G - (A + B).card := card_compl _
  have hSle : (A + B).card ≤ Fintype.card G := card_le_univ _
  by_cases hU : ∃ b ∈ B, 1 ≤ NU B A b
  · obtain ⟨b, hb, hb1⟩ := hU
    have hb1' : NU B A b = 1 := le_antisymm (hNUb b hb) hb1
    obtain ⟨a0, hU0⟩ := card_eq_one.1 hb1'
    have ha0 : a0 ∈ A.filter (fun a => ∀ b' ∈ B, ∀ a' ∈ A, b' + a' = b + a → b' = b) := by
      rw [hU0]; exact mem_singleton_self _
    obtain ⟨ha0A, ha0u⟩ := mem_filter.1 ha0
    set B' := B.erase b
    have hB'c : B'.card + 1 = B.card := card_erase_add_one hb
    have hsum : A + B' = (A + B).erase (a0 + b) := by
      ext z; rw [mem_erase]; constructor
      · intro hz; obtain ⟨a, ha, b', hb', rfl⟩ := mem_add.1 hz
        obtain ⟨hbb, hb'B⟩ := mem_erase.1 hb'
        refine ⟨fun e => hbb ?_, add_mem_add ha hb'B⟩
        exact ha0u b' hb'B a ha (by rw [add_comm b' a, e, add_comm])
      · rintro ⟨hz, hzS⟩
        obtain ⟨a, ha, b', hb', rfl⟩ := mem_add.1 hzS
        by_cases hbb : b' = b
        · subst hbb
          have haU : a ∉ A.filter (fun a => ∀ b'' ∈ B, ∀ a' ∈ A, b'' + a' = b' + a → b'' = b') := by
            intro h; rw [hU0, mem_singleton] at h; exact hz (by rw [h])
          have : ¬ (∀ b'' ∈ B, ∀ a'' ∈ A, b'' + a'' = b' + a → b'' = b') :=
            fun h => haU (mem_filter.2 ⟨ha, h⟩)
          push Not at this
          obtain ⟨b'', hb'', a'', ha'', e, hne⟩ := this
          exact mem_add.2 ⟨a'', ha'', b'', mem_erase.2 ⟨hne, hb''⟩, by rw [add_comm a'' b'', e, add_comm]⟩
        · exact add_mem_add ha (mem_erase.2 ⟨hbb, hb'⟩)
    have hu : a0 + b ∈ A + B := add_mem_add ha0A hb
    have hcer : ((A + B).erase (a0 + b)).card + 1 = (A + B).card := card_erase_add_one hu
    have hc' : (A + B').card = A.card + B'.card := by rw [hsum]; omega
    have hap' : Ape (A + B') := by
      rw [hsum]; intro k hk; by_contra hk0
      have hEn : ((A + B).erase (a0 + b)).Nonempty := card_pos.1 (by omega)
      set H := ((A + B).erase (a0 + b)).addStabSubgroup hEn
      apply hqS
      obtain ⟨s, hs⟩ := id hEn
      have hper : ∀ x ∈ (A + B).erase (a0 + b), ∀ h ∈ H, x + h ∈ (A + B).erase (a0 + b) :=
        fun x hx h hh => by rw [add_comm x h]; exact (mem_addStab' hEn).1 ((mem_addStabSubgroup _).1 hh) x hx
      refine ⟨H, ?_, a0 + b, fun x hx hxu h hh => ?_, s, mem_of_mem_erase hs, ?_⟩
      · intro hb0; apply hk0
        have : k ∈ H := (mem_addStabSubgroup _).2 hk
        rw [hb0] at this; exact this
      · have : x ∈ (A + B).erase (a0 + b) :=
          mem_erase.2 ⟨fun e => hxu (by rw [e, sub_self]; exact H.zero_mem), hx⟩
        exact mem_of_mem_erase (hper x this h hh)
      · intro hsu
        have := hper s hs (a0 + b - s) (by have := H.neg_mem hsu; rwa [neg_sub] at this)
        rw [show s + (a0 + b - s) = a0 + b by abel] at this
        exact (notMem_erase _ _) this
    have hC3' : 3 ≤ (A + B')ᶜ.card := by rw [card_compl, hsum]; omega
    have hC4' : 4 ≤ (A + B')ᶜ.card := by rw [card_compl, hsum]; omega
    apply hnsA
    refine ns_of_pair hc' hap' hC3' (by omega) (by omega) hgA hqA
      (fun hnX hnY => ⟨gen_of hc' hap' hnX (by omega) hgA hqA, notqp_of hc' hap' hnX hnY hgA hqA⟩)
      (fun hnX hnY hdp' => ?_)
    have hcore' : Core A B' := ⟨hc', hap', hnX, hnY, hgA, hqA, hdp'⟩
    by_cases h4 : 4 ≤ B'.card
    · exact IH B'.card (by omega) A B' rfl hcore' hA3 h4 hC4'
    · exfalso
      refine three_false hcore' hA3 (by omega) hnsA (notMem_erase b B) (a0 := a0) ?_
      intro x hx hx0
      rw [hsum]
      exact mem_erase.2 ⟨fun e => hx0 (add_right_cancel e), add_mem_add hx hb⟩
  · push Not at hU
    have h2 : ∀ c ∈ B + A, TwoRep B A c := by
      intro c hc
      obtain ⟨b, hb, a, ha, rfl⟩ := mem_add.1 hc
      have h0 : NU B A b = 0 := by have := hU b hb; omega
      have hnot : a ∉ A.filter (fun a => ∀ b' ∈ B, ∀ a' ∈ A, b' + a' = b + a → b' = b) := by
        intro h
        have := card_pos.2 ⟨a, h⟩
        unfold NU at h0; omega
      rw [mem_filter] at hnot; push Not at hnot
      obtain ⟨b', hb', a', ha', e, hne⟩ := hnot ha
      refine ⟨a, ha, a', ha', fun h => hne ?_, by simpa using hb, ?_⟩
      · rw [h] at e; exact add_right_cancel e
      · rw [← e]; simpa using hb'
    obtain ⟨a, ha⟩ := hAn
    have := lem415' ha hA3 hgA hBne h2
    rw [add_comm B A, hc, hA3, show 3 + B.card - B.card = 3 by omega] at this
    omega

/-- **`Small3Stmt`** (source pp. 32–34). -/
theorem small3 : Small3Stmt := by
  intro G _ _ _ _ A B hcore hA3 hB4 hC4
  exact small3_aux _ A B rfl hcore hA3 hB4 hC4

end BridgePlan.Cited.G41
