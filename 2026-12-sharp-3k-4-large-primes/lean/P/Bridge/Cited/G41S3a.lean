import P.Bridge.Cited.G41Cd

/-!
# The case `|A| = 3`, part 1: excluded relations for a three-element set

`A = {x, y, z}` (three elements), generating, aperiodic, not near-structured and not quasi-periodic:
* `ap_mid`, `ap_four`: a midpoint relation or `z − x = 3(y − x)` makes `A` (with one point) a progression;
* `qp2`, `qp3`: `2(y − x) = 0` or `3(y − x) = 0` makes `A` (with one point) quasi-periodic;
* `excl`: with `A = {a, a + d, a + α}` and `ψ(i, j) = i d + j α`, `ψ w ≠ 0` for the eighteen vectors `w ∈ K`;
* `consec`: `ψ p + ψ s = ψ q` with `p, q ∈ L6` forces `p ∈ good`, from a finite check (`chk s good`, by
  `decide`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

open Trio

set_option linter.unusedSectionVars false

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A set listed as a progression with a generating difference is an arithmetic progression. -/
theorem isAP_seq {W : Finset G} {c e : G} {m : ℕ} (hmem : ∀ w ∈ W, ∃ i < m, w = c + i • e)
    (hcard : W.card = m) (hg : Gen W) : IsAP W := by
  have hD : AddSubgroup.zmultiples e = ⊤ := by
    have hc : ∀ w ∈ W, w - c ∈ AddSubgroup.zmultiples e := by
      intro w hw; obtain ⟨i, -, rfl⟩ := hmem w hw
      rw [add_sub_cancel_left]; exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples e) i
    exact top_of_gen hg hc
  obtain ⟨N, i, φ, hφ, hφe⟩ := iso_of_gen hD
  have hN := card_of_bij hφ
  have hsub : W.image φ ⊆ I (φ c) m := by
    intro u hu
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hu
    obtain ⟨j, hj, rfl⟩ := hmem w hw
    exact mem_I.2 ⟨j, hj, by rw [map_add, map_nsmul, hφe, nsmul_eq_mul, mul_one]⟩
  have hm : m ≤ N := by rw [← hcard, ← hN]; exact card_le_univ W
  refine ⟨N, i, φ, φ c, hφ, ?_⟩
  rw [hcard]
  exact eq_of_subset_of_card_le hsub (by rw [card_I hm, card_image_of_injective _ hφ.1, hcard])

theorem gen_sub {X Y : Finset G} (h : X ⊆ Y) (hg : Gen X) : Gen Y := by
  unfold Gen at *; rw [eq_top_iff, ← hg]
  exact clo_le fun a ha a' ha' => sub_mem_clo (h ha) (h ha')

theorem ns_of_isAP {W : Finset G} {p : G} (h : IsAP (insert p W)) : NS W := ⟨p, Or.inr h⟩

/-- Midpoint relation: `A = {x, y, z}` with `x + z = 2y` is a progression. -/
theorem ap_mid {A : Finset G} {x y z : G} (hA : A = {x, y, z}) (hc : A.card = 3) (hg : Gen A)
    (h : x + z = y + y) : IsAP A :=
  isAP_seq (c := x) (e := y - x) (m := 3) (fun w hw => by
    rw [hA] at hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨0, by norm_num, by simp⟩
    · exact ⟨1, by norm_num, by simp⟩
    · exact ⟨2, by norm_num, by rw [two_nsmul, show w = y + y - x by rw [← h]; abel]; abel⟩) hc hg

/-- `A = {x, y, z}` with `z − x = 3(y − x)`: `A ∪ {x + 2(y − x)}` is a progression. -/
theorem ap_four {A : Finset G} {x y z : G} (hA : A = {x, y, z}) (hc : A.card = 3) (hg : Gen A)
    (h : z - x = (y - x) + (y - x) + (y - x)) (hn : x + ((y - x) + (y - x)) ∉ A) :
    IsAP (insert (x + ((y - x) + (y - x))) A) :=
  isAP_seq (c := x) (e := y - x) (m := 4) (fun w hw => by
    rw [hA] at hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨2, by norm_num, by rw [two_nsmul]⟩
    · exact ⟨0, by norm_num, by simp⟩
    · exact ⟨1, by norm_num, by simp⟩
    · exact ⟨3, by norm_num, by rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul, ← h]; abel⟩)
    (by rw [card_insert_of_notMem hn, hc]) (gen_sub (subset_insert _ _) hg)

/-- Elements of `⟨e⟩` when `m e = 0`. -/
theorem mem_zmul_small {e h : G} {m : ℕ} (hm : 0 < m) (he : m • e = 0)
    (hh : h ∈ AddSubgroup.zmultiples e) : ∃ i < m, h = i • e := by
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hh
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hlt := Int.emod_lt_of_pos k hm'
  have hnn := Int.emod_nonneg k hm'.ne'
  refine ⟨(k % m).toNat, by omega, ?_⟩
  rw [← natCast_zsmul, Int.toNat_of_nonneg hnn]
  conv_lhs => rw [← Int.mul_ediv_add_emod k m]
  rw [add_zsmul, mul_comm, mul_zsmul, natCast_zsmul, he, zsmul_zero, zero_add]

/-- `2(y − x) = 0` with `A = {x, y, z}`: `A` is quasi-periodic. -/
theorem qp2 {A : Finset G} {x y z : G} (hA : A = {x, y, z}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : (y - x) + (y - x) = 0) : QP A := by
  set e := y - x with hedef
  have he0 : e ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
  have h2 : 2 • e = 0 := by rw [two_nsmul]; exact h
  refine ⟨AddSubgroup.zmultiples e, fun hb => he0 (by
    have := AddSubgroup.mem_zmultiples e; rw [hb] at this; exact this), z,
    fun w hw hwz g hg => ?_, x, by rw [hA]; simp, fun hxz' => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_zmul_small (by norm_num) h2 hg
    rw [hA] at hw ⊢; simp only [mem_insert, mem_singleton] at hw ⊢
    interval_cases i
    · simp only [zero_nsmul, add_zero]; rcases hw with rfl | rfl | rfl <;> simp
    · rw [one_nsmul]
      rcases hw with rfl | rfl | rfl
      · right; left; rw [hedef]; abel
      · left; rw [show w + e = x + (e + e) by rw [hedef]; abel, h, add_zero]
      · exact absurd (by simp) hwz
  · obtain ⟨i, hi, hie⟩ := mem_zmul_small (by norm_num) h2 hxz'
    interval_cases i
    · simp at hie; exact hxz (sub_eq_zero.1 hie)
    · rw [one_nsmul] at hie
      apply hyz
      have : z = x - e := by rw [← hie]; abel
      rw [this, show x - e = x + e - (e + e) by abel, h, sub_zero, hedef]; abel

/-- `3(y − x) = 0` with `A = {x, y, z}`, `z ∉ x + ⟨y − x⟩`: `A ∪ {x + 2(y − x)}` is quasi-periodic. -/
theorem qp3 {A : Finset G} {x y z : G} (hA : A = {x, y, z}) (hxy : x ≠ y)
    (h : (y - x) + (y - x) + (y - x) = 0) (hz : z - x ∉ AddSubgroup.zmultiples (y - x)) :
    QP (insert (x + ((y - x) + (y - x))) A) := by
  set e := y - x with hedef
  have he0 : e ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
  have h3 : 3 • e = 0 := by rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul]; exact h
  have hy : y = x + e := by rw [hedef]; abel
  refine ⟨AddSubgroup.zmultiples e, fun hb => he0 (by
    have := AddSubgroup.mem_zmultiples e; rw [hb] at this; exact this), z,
    fun w hw hwz g hg => ?_, x, by rw [hA]; simp, fun hxz' => hz ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_zmul_small (by norm_num) h3 hg
    have hw' : w = x ∨ w = x + e ∨ w = x + (e + e) := by
      rw [hA] at hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with h1 | h1 | h1 | h1
      · exact Or.inr (Or.inr h1)
      · exact Or.inl h1
      · exact Or.inr (Or.inl (h1.trans hy))
      · exact absurd (by rw [h1, sub_self]; exact AddSubgroup.zero_mem _) hwz
    have hgoal : ∀ v, (v = x ∨ v = x + e ∨ v = x + (e + e)) → v ∈ insert (x + (e + e)) A := by
      rintro v (rfl | rfl | rfl)
      · rw [hA]; simp
      · rw [hA, ← hy]; simp
      · exact mem_insert_self _ _
    apply hgoal
    interval_cases i <;> simp only [zero_nsmul, one_nsmul, two_nsmul, add_zero] <;>
      rcases hw' with rfl | rfl | rfl
    all_goals first
      | (left; abel_nf; done) | (right; left; abel_nf; done) | (right; right; abel_nf; done)
      | (left; rw [show x + (e + e) + e = x + (e + e + e) by abel, h, add_zero])
      | (left; rw [show x + e + (e + e) = x + (e + e + e) by abel, h, add_zero])
      | (right; left; rw [show x + (e + e) + (e + e) = x + (e + e + e) + e by abel, h, add_zero])
      | skip
  · have := AddSubgroup.neg_mem _ hxz'; rwa [neg_sub] at this

/-- `ψ(i, j) = i d + j α`. -/
def psi (d α : G) (p : ℤ × ℤ) : G := p.1 • d + p.2 • α

theorem psi_add (d α : G) (p q : ℤ × ℤ) : psi d α (p + q) = psi d α p + psi d α q := by
  simp only [psi, Prod.fst_add, Prod.snd_add, add_zsmul]; abel

theorem psi_neg (d α : G) (p : ℤ × ℤ) : psi d α (-p) = -psi d α p := by
  simp only [psi, Prod.fst_neg, Prod.snd_neg, neg_zsmul]; abel

theorem psi_sub (d α : G) (p q : ℤ × ℤ) : psi d α (p - q) = psi d α p - psi d α q := by
  rw [sub_eq_add_neg, psi_add, psi_neg, ← sub_eq_add_neg]

/-- The sums of `{0, d, α}` with itself. -/
abbrev L6 : List (ℤ × ℤ) := [(0,0),(1,0),(0,1),(2,0),(1,1),(0,2)]

/-- The excluded relations. -/
abbrev Kl : List (ℤ × ℤ) := [(1,0),(0,1),(-1,1),(2,0),(0,2),(-2,2),(3,0),(0,3),(-3,3),(-2,1),(1,1),
  (-3,1),(2,1),(-3,2),(1,2),(-1,2),(-1,3),(-2,3)]

/-- The finite check behind the consecutive-pair arguments. -/
def chk (s : ℤ × ℤ) (good : List (ℤ × ℤ)) : Bool :=
  L6.all fun p => L6.all fun q =>
    if p + s = q then good.contains p else (Kl.contains (p + s - q) || Kl.contains (-(p + s - q)))

theorem chk_d : chk (1,0) [(0,0),(1,0),(0,1)] = true := by decide
theorem chk_a : chk (0,1) [(0,0),(1,0),(0,1)] = true := by decide
theorem chk_ad : chk (-1,1) [(1,0),(2,0),(1,1)] = true := by decide

/-- The consecutive-pair argument. -/
theorem consec {d α : G} (hK : ∀ w ∈ Kl, psi d α w ≠ 0) {s : ℤ × ℤ} {good : List (ℤ × ℤ)}
    (hchk : chk s good = true) {p q : ℤ × ℤ} (hp : p ∈ L6) (hq : q ∈ L6)
    (h : psi d α p + psi d α s = psi d α q) : p ∈ good := by
  unfold chk at hchk
  rw [List.all_eq_true] at hchk
  have h1 := hchk p hp
  rw [List.all_eq_true] at h1
  have h2 := h1 q hq
  by_cases hpq : p + s = q
  · rw [if_pos hpq] at h2; exact List.contains_iff_mem.1 h2
  · rw [if_neg hpq, Bool.or_eq_true] at h2
    have h0 : psi d α (p + s - q) = 0 := by rw [psi_sub, psi_add, h, sub_self]
    rcases h2 with h2 | h2
    · exact absurd h0 (hK _ (List.contains_iff_mem.1 h2))
    · exact absurd (by rw [psi_neg, h0, neg_zero]) (hK _ (List.contains_iff_mem.1 h2))

theorem rel_of {d α u v : G} {w : ℤ × ℤ} (h0 : psi d α w = 0) (h : u - v = psi d α w) : u = v :=
  sub_eq_zero.1 (h.trans h0)

set_option maxHeartbeats 4000000 in
/-- **The excluded relations** for `A = {a, a + d, a + α}`. -/
theorem excl {A : Finset G} {a d α : G} (hA : A = {a, a + d, a + α}) (hd : d ≠ 0) (hα : α ≠ 0)
    (hdα : d ≠ α) (hg : Gen A) (hap : Ape A) (hns : ¬ NS A) (hq : ¬ QP A) :
    ∀ w ∈ Kl, psi d α w ≠ 0 := by
  have n1 : a ≠ a + d := fun h => hd (by simpa using h.symm)
  have n2 : a ≠ a + α := fun h => hα (by simpa using h.symm)
  have n3 : a + d ≠ a + α := fun h => hdα (add_left_cancel h)
  have perm : ∀ x y z : G, ({x, y, z} : Finset G) = {a, a + d, a + α} →
      A = {x, y, z} := fun x y z h => by rw [hA, h]
  -- the generic contradictions
  have F2 : ∀ x y z : G, A = {x, y, z} → x ≠ y → x ≠ z → y ≠ z → (y - x) + (y - x) = 0 → False :=
    fun x y z hA' hxy hxz hyz h => hq (qp2 hA' hxy hxz hyz h)
  have F3 : ∀ x y z : G, A = {x, y, z} → x ≠ y → x ≠ z → y ≠ z →
      (y - x) + (y - x) + (y - x) = 0 → False := by
    intro x y z hA' hxy hxz hyz h
    apply hns
    refine ⟨x + ((y - x) + (y - x)), Or.inl (qp3 hA' hxy h ?_)⟩
    intro hz
    obtain ⟨i, hi, hie⟩ := mem_zmul_small (m := 3) (by norm_num) (by
      rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul]; exact h) hz
    interval_cases i
    · simp at hie; exact hxz (sub_eq_zero.1 hie).symm
    · rw [one_nsmul] at hie; exact hyz (by rw [show z = x + (z - x) by abel, hie]; abel)
    · rw [two_nsmul] at hie
      apply hxy
      have he : y - x = 0 := hap (y - x) (by
        rw [hA'] at *
        rw [mem_addStab' (insert_nonempty _ _)]
        intro w hw; simp only [mem_insert, mem_singleton] at hw ⊢
        have hz' : z = x + ((y - x) + (y - x)) := by rw [← hie]; abel
        rcases hw with hw | hw | hw <;> rw [hw]
        · right; left; abel
        · right; right; rw [hz']; abel
        · left; rw [hz', show y - x + (x + (y - x + (y - x))) = x + (y - x + (y - x) + (y - x)) by abel,
            h, add_zero])
      exact (sub_eq_zero.1 he).symm
  have FM : ∀ x y z : G, A = {x, y, z} → x + z = y + y → False := fun x y z hA' h =>
    hns ⟨x, Or.inr (by
      rw [insert_eq_of_mem (by rw [hA']; simp)]
      exact ap_mid hA' (by rw [hA, card_insert_of_notMem (by simp [n1, n2]),
        card_insert_of_notMem (by simp [n3]), card_singleton]) hg h)⟩
  have F4 : ∀ x y z : G, A = {x, y, z} → x ≠ y → x ≠ z → y ≠ z → (y - x) + (y - x) ≠ 0 →
      z - x = (y - x) + (y - x) + (y - x) → False := by
    intro x y z hA' hxy hxz hyz h2 h
    have hn : x + ((y - x) + (y - x)) ∉ A := by
      rw [hA']; simp only [mem_insert, mem_singleton, not_or]
      refine ⟨fun e => h2 (add_eq_left.1 e), fun e => hxy ?_, fun e => hxy ?_⟩
      · have h3 : (x + ((y - x) + (y - x))) - y = y - x := by abel
        rw [e, sub_self] at h3; exact (sub_eq_zero.1 h3.symm).symm
      · have h3 : z - (x + ((y - x) + (y - x))) = y - x := by
          rw [show z = x + (z - x) by abel, h]; abel
        rw [← e, sub_self] at h3; exact (sub_eq_zero.1 h3.symm).symm
    exact hns ⟨_, Or.inr (ap_four hA' (by rw [hA', card_insert_of_notMem (by simp [hxy, hxz]),
      card_insert_of_notMem (by simp [hyz]), card_singleton]) hg h hn)⟩
  -- torsion of order two first
  have t2d : d + d ≠ 0 := fun h => F2 a (a + d) (a + α) hA n1 n2 n3 (by rw [add_sub_cancel_left]; exact h)
  have t2a : α + α ≠ 0 := fun h => F2 a (a + α) (a + d) (perm _ _ _ (by ext; simp; tauto)) n2 n1 n3.symm
    (by rw [add_sub_cancel_left]; exact h)
  have t2ad : (α - d) + (α - d) ≠ 0 := fun h => F2 (a + d) (a + α) a (perm _ _ _ (by ext; simp; tauto))
    n3 n1.symm n2.symm (by rw [show a + α - (a + d) = α - d by abel]; exact h)
  have t2nd : (-d) + (-d) ≠ 0 := fun h => t2d (by rw [← neg_eq_zero, neg_add]; exact h)
  have t2na : (-α) + (-α) ≠ 0 := fun h => t2a (by rw [← neg_eq_zero, neg_add]; exact h)
  have t2nad : (-(α - d)) + (-(α - d)) ≠ 0 := fun h => t2ad (by rw [← neg_eq_zero, neg_add]; exact h)
  intro w hw h0
  simp only [Kl, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact hd (by simpa [psi] using h0)
  · exact hα (by simpa [psi] using h0)
  · exact hdα (rel_of h0 (by simp [psi]; abel)).symm
  · exact t2d (by simpa [psi, two_zsmul] using h0)
  · exact t2a (by simpa [psi, two_zsmul] using h0)
  · exact t2ad (by rw [← h0]; simp [psi]; abel)
  · exact F3 a (a + d) (a + α) hA n1 n2 n3 (by rw [← h0]; simp [psi]; abel)
  · exact F3 a (a + α) (a + d) (perm _ _ _ (by ext; simp; tauto)) n2 n1 n3.symm
      (by rw [← h0]; simp [psi]; abel)
  · exact F3 (a + d) (a + α) a (perm _ _ _ (by ext; simp; tauto)) n3 n1.symm n2.symm
      (by rw [← h0]; simp [psi]; abel)
  · exact FM a (a + d) (a + α) hA (rel_of h0 (by simp [psi]; abel))
  · exact FM (a + α) a (a + d) (perm _ _ _ (by ext; simp; tauto)) (rel_of h0 (by simp [psi]; abel))
  · exact F4 a (a + d) (a + α) hA n1 n2 n3 (by rw [add_sub_cancel_left]; exact t2d)
      (rel_of h0 (by simp [psi]; abel))
  · exact F4 (a + d) a (a + α) (perm _ _ _ (by ext; simp; tauto)) n1.symm n3 n2
      (by rw [show a - (a + d) = -d by abel]; exact t2nd)
      (rel_of h0 (by simp [psi]; abel))
  · exact F4 (a + α) (a + d) a (perm _ _ _ (by ext; simp; tauto)) n3.symm n2.symm n1.symm
      (by rw [show a + d - (a + α) = -(α - d) by abel]; exact t2nad)
      (rel_of h0 (by simp [psi]; abel))
  · exact F4 (a + α) a (a + d) (perm _ _ _ (by ext; simp; tauto)) n2.symm n3.symm n1
      (by rw [show a - (a + α) = -α by abel]; exact t2na)
      (rel_of h0 (by simp [psi]; abel))
  · exact FM a (a + α) (a + d) (perm _ _ _ (by ext; simp; tauto)) (rel_of h0 (by simp [psi]; abel)).symm
  · exact F4 a (a + α) (a + d) (perm _ _ _ (by ext; simp; tauto)) n2 n1 n3.symm
      (by rw [add_sub_cancel_left]; exact t2a) (rel_of h0 (by simp [psi]; abel)).symm
  · exact F4 (a + d) (a + α) a (perm _ _ _ (by ext; simp; tauto)) n3 n1.symm n2.symm
      (by rw [show a + α - (a + d) = α - d by abel]; exact t2ad) (rel_of h0 (by simp [psi]; abel)).symm

end BridgePlan.Cited.G41
