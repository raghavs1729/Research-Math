import P.Bridge.Cited.G41Near

/-!
# Grynkiewicz's Theorem 4.1: the two-point periodic completion (pp. 30–32), cyclic groups

* `near2_top`: if `A + B` misses exactly two points of `G` and `A` is non-extendible, then (16).
* `near2_core`: the final case analysis (subgroup of order 2, two cosets on each side carrying the
  "bad pairs"), using `cl16` and, for "all four pairs bad", `two_order_two`.
* `near2`: the two-point case.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

open Trio

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `A + B` misses exactly two points: (16). -/
theorem near2_top {A B : Finset G} (hc : (A + B).card = A.card + B.card) (hnA : NonExt A B)
    {γ1 γ2 : G} (h1 : γ1 ∉ A + B) (h2 : γ2 ∉ A + B) (h12 : γ1 ≠ γ2)
    (hS : ∀ z, z ∈ A + B ∨ z = γ1 ∨ z = γ2) : E16 A B := by
  classical
  have hn : Fintype.card G = (A + B).card + 2 := by
    have : (univ : Finset G) = insert γ1 (insert γ2 (A + B)) := by
      ext z; simp only [mem_univ, mem_insert, true_iff]
      rcases hS z with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    rw [← card_univ, this, card_insert_of_notMem (by simp [h12, h1]), card_insert_of_notMem h2]
  -- `α ∉ A` with `γ1 − α ∉ B`
  obtain ⟨α, hαA, hαB⟩ : ∃ α, α ∉ A ∧ γ1 - α ∉ B := by
    by_contra hall; push Not at hall
    have hsub : Aᶜ.image (fun x => γ1 - x) ⊆ B := by
      intro z hz; obtain ⟨x, hx, rfl⟩ := mem_image.1 hz; exact hall x (mem_compl.1 hx)
    have := card_le_card hsub
    rw [card_image_of_injective _ sub_right_injective, card_compl] at this
    omega
  obtain ⟨β, hβB, hβA⟩ : ∃ β, β ∉ B ∧ γ1 - β ∉ insert α A := by
    by_contra hall; push Not at hall
    have hsub : Bᶜ.image (fun x => γ1 - x) ⊆ insert α A := by
      intro z hz; obtain ⟨x, hx, rfl⟩ := mem_image.1 hz; exact hall x (mem_compl.1 hx)
    have := card_le_card hsub
    rw [card_image_of_injective _ sub_right_injective, card_compl,
      card_insert_of_notMem hαA] at this
    omega
  set Z := insert α A + insert β B
  have hγZ : γ1 ∉ Z := by
    intro hz
    obtain ⟨u, hu, v, hv, e⟩ := mem_add.1 hz
    rcases mem_insert.1 hv with hv | hv
    · subst hv; exact hβA (by rw [← e]; simpa using hu)
    · rcases mem_insert.1 hu with hu | hu
      · subst hu; exact hαB (by rw [← e]; simpa using hv)
      · exact h1 (by rw [← e]; exact add_mem_add hu hv)
  have hZle : Z.card + 1 ≤ Fintype.card G := by
    have : Z ⊆ univ.erase γ1 := fun z hz => mem_erase.2 ⟨fun h => hγZ (h ▸ hz), mem_univ _⟩
    have := card_le_card this
    rw [card_erase_of_mem (mem_univ _), card_univ] at this
    have : 0 < Fintype.card G := Fintype.card_pos_iff.2 ⟨γ1⟩
    omega
  obtain ⟨b, hb, hαb⟩ := hnA α hαA
  have hZge : (A + B).card + 1 ≤ Z.card := by
    have hsub : insert (α + b) (A + B) ⊆ Z := by
      intro z hz
      rcases mem_insert.1 hz with hz | hz
      · rw [hz]; exact add_mem_add (mem_insert_self _ _) (mem_insert_of_mem hb)
      · exact add_subset_add (subset_insert _ _) (subset_insert _ _) hz
    have := card_le_card hsub
    rwa [card_insert_of_notMem hαb] at this
  refine ⟨α, β, ?_⟩
  rw [card_insert_of_notMem hαA, card_insert_of_notMem hβB, show insert α A + insert β B = Z from rfl]
  omega

/-- The final case analysis. -/
theorem near2_core [IsAddCyclic G] {A B T : Finset G} {H : AddSubgroup G} {γ γ' : G}
    (hc : (A + B).card = A.card + B.card) (hST : A + B ⊆ T)
    (hT : ∀ t ∈ T, t ∈ A + B ∨ t = γ ∨ t = γ') (hTH : ∀ t ∈ T, ∀ h ∈ H, t + h ∈ T)
    (hγ : γ ∉ A + B) (hγ' : γ' ∉ A + B) (hγγ : γ' - γ ∉ H) {g : G} (hg0 : g ≠ 0) (hHg : ∀ h ∈ H, h = 0 ∨ h = g)
    (hgH : g ∈ H)
    {a a' b b' : G} (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B)
    (haa : a - a' ∉ H) (hbb : b - b' ∉ H) (hab : a + b - γ ∈ H)
    (hab' : a' + b' - γ ∈ H ∨ a' + b' - γ' ∈ H)
    (hcA : ∀ x ∈ A, ∀ y ∈ B, (x + y - γ ∈ H ∨ x + y - γ' ∈ H) → x - a ∈ H ∨ x - a' ∈ H)
    (hcB : ∀ x ∈ A, ∀ y ∈ B, (x + y - γ ∈ H ∨ x + y - γ' ∈ H) → y - b ∈ H ∨ y - b' ∈ H)
    (hhit : ∃ x ∈ A, ∃ y ∈ B, x + y - γ' ∈ H) : E16 A B := by
  -- small congruence helpers
  have tr : ∀ {x y z : G}, x - y ∈ H → y - z ∈ H → x - z ∈ H := by
    intro x y z h1 h2
    have := H.add_mem h1 h2; rwa [show x - y + (y - z) = x - z by abel] at this
  have sy : ∀ {x y : G}, x - y ∈ H → y - x ∈ H := by
    intro x y h
    have := H.neg_mem h; rwa [neg_sub] at this
  -- `γ ≢ γ'`
  have hne : ∀ {s : G}, s - γ ∈ H → s - γ' ∈ H → False := fun h1 h2 => hγγ (tr (sy h2) h1)
  -- shifting a coordinate within its coset
  have shA : ∀ {x x' y w : G}, x - x' ∈ H → x + y - w ∈ H → x' + y - w ∈ H := by
    intro x x' y w h1 h2
    have := H.sub_mem h2 h1; rwa [show x + y - w - (x - x') = x' + y - w by abel] at this
  have shB : ∀ {x y y' w : G}, y - y' ∈ H → x + y - w ∈ H → x + y' - w ∈ H := by
    intro x y y' w h1 h2
    have := H.sub_mem h2 h1; rwa [show x + y - w - (y - y') = x + y' - w by abel] at this
  rcases hab' with hab' | hab'
  · -- both colour `γ`: the other colour is carried by `(a, b')` or `(a', b)`
    obtain ⟨x, hx, y, hy, hxy⟩ := hhit
    have hP : a + b' - γ' ∈ H ∨ a' + b - γ' ∈ H := by
      rcases hcA x hx y hy (Or.inr hxy) with hxa | hxa <;>
        rcases hcB x hx y hy (Or.inr hxy) with hyb | hyb
      · exact absurd (shB hyb (shA hxa hxy)) (fun h => hne hab h)
      · exact Or.inl (shB hyb (shA hxa hxy))
      · exact Or.inr (shB hyb (shA hxa hxy))
      · exact absurd (shB hyb (shA hxa hxy)) (fun h => hne hab' h)
    by_cases P1 : a + b' - γ' ∈ H <;> by_cases P2 : a' + b - γ' ∈ H
    · -- all four pairs bad: two elements of order 2
      exfalso
      have hT1 : a + b ∈ T := hST (add_mem_add ha hb)
      have e1 : a + b - γ = g := (hHg _ hab).resolve_left (fun h => hγ (by
        rw [sub_eq_zero] at h; rw [← h]; exact add_mem_add ha hb))
      have e2 : a' + b' - γ = g := (hHg _ hab').resolve_left (fun h => hγ (by
        rw [sub_eq_zero] at h; rw [← h]; exact add_mem_add ha' hb'))
      have e3 : a + b' - γ' = g := (hHg _ P1).resolve_left (fun h => hγ' (by
        rw [sub_eq_zero] at h; rw [← h]; exact add_mem_add ha hb'))
      have e4 : a' + b - γ' = g := (hHg _ P2).resolve_left (fun h => hγ' (by
        rw [sub_eq_zero] at h; rw [← h]; exact add_mem_add ha' hb))
      have hd : (b - b') + (b - b') = 0 := by
        have : b - b' = γ - γ' := by
          have := congrArg₂ (· - ·) e1 e3; simp only [sub_self] at this
          rw [← sub_eq_zero]; rw [← this]; abel
        have : b' - b = γ - γ' := by
          have := congrArg₂ (· - ·) e2 e4; simp only [sub_self] at this
          rw [← sub_eq_zero]; rw [← this]; abel
        rw [show (b - b') + (b - b') = (b - b') - (b' - b) by abel, ‹b' - b = γ - γ'›,
          ‹b - b' = γ - γ'›, sub_self]
      have hg2 : g + g = 0 := by
        rcases hHg _ (H.add_mem hgH hgH) with h | h
        · exact h
        · exact absurd (by have := h; rwa [add_eq_right] at this) hg0
      have hd0 : b - b' ≠ 0 := fun h => hbb (by rw [h]; exact H.zero_mem)
      have := two_order_two hd0 hg0 hd hg2
      exact hbb (this ▸ hgH)
    · -- `(a, b')` bad, `(a', b)` not
      refine cl16 hc hST hT hTH hγ (a1 := a') (b0 := b') (a0 := a) (b1 := b) ha' ha hb' hb
        ?_ ?_ ?_ ?_ P2
      · have := H.neg_mem hab'; rwa [show -(a' + b' - γ) = γ - b' - a' by abel] at this
      · have := H.neg_mem hab; rwa [show -(a + b - γ) = γ - a - b by abel] at this
      · intro y hy hy'
        rcases hcB a' ha' y hy (Or.inr hy') with h | h
        · exact P2 (shB h hy')
        · exact hne hab' (shB h hy')
      · intro x hx hx'
        rcases hcA x hx b hb (Or.inr hx') with h | h
        · exact hne hab (shA h hx')
        · exact P2 (shA h hx')
    · -- `(a', b)` bad, `(a, b')` not
      refine cl16 hc hST hT hTH hγ (a1 := a) (b0 := b) (a0 := a') (b1 := b') ha ha' hb hb'
        ?_ ?_ ?_ ?_ P1
      · have := H.neg_mem hab; rwa [show -(a + b - γ) = γ - b - a by abel] at this
      · have := H.neg_mem hab'; rwa [show -(a' + b' - γ) = γ - a' - b' by abel] at this
      · intro y hy hy'
        rcases hcB a ha y hy (Or.inr hy') with h | h
        · exact hne hab (shB h hy')
        · exact P1 (shB h hy')
      · intro x hx hx'
        rcases hcA x hx b' hb' (Or.inr hx') with h | h
        · exact P1 (shA h hx')
        · exact hne hab' (shA h hx')
    · exact absurd hP (by push Not; exact ⟨P1, P2⟩)
  · -- different colours: only `(a, b)` and `(a', b')` are bad
    refine cl16 hc hST hT hTH hγ (a1 := a) (b0 := b) (a0 := a) (b1 := b) ha ha hb hb ?_ ?_ ?_ ?_ ?_
    · have := H.neg_mem hab; rwa [show -(a + b - γ) = γ - b - a by abel] at this
    · have := H.neg_mem hab; rwa [show -(a + b - γ) = γ - a - b by abel] at this
    · intro y hy hy'
      rcases hcB a ha y hy (Or.inr hy') with h | h
      · exact hne hab (shB h hy')
      · exact haa (by
          have h1 := shB h hy'
          have := H.sub_mem h1 hab'
          rwa [show a + b' - γ' - (a' + b' - γ') = a - a' by abel] at this)
    · intro x hx hx'
      rcases hcA x hx b hb (Or.inr hx') with h | h
      · exact hne hab (shA h hx')
      · exact hbb (by
          have h1 := shA h hx'
          have := H.sub_mem h1 hab'
          rwa [show a' + b - γ' - (a' + b' - γ') = b - b' by abel] at this)
    · exact fun h => hne hab h

set_option maxHeartbeats 4000000 in
/-- **Two-point periodic completion** (cyclic group): (16). -/
theorem near2 [IsAddCyclic G] {A B : Finset G} (hc : (A + B).card = A.card + B.card)
    (hap : Ape (A + B)) (hnA : NonExt A B) (hnB : NonExt B A) (hgA : Gen A) (hgB : Gen B)
    (hqA : ¬ QP A) (hqB : ¬ QP B) (hAn : A.Nonempty) (hBn : B.Nonempty)
    {γ1 γ2 : G} (h1 : γ1 ∉ A + B) (h2 : γ2 ∉ A + B) (h12 : γ1 ≠ γ2)
    (hT : ¬ Ape (insert γ1 (insert γ2 (A + B)))) : E16 A B := by
  classical
  have hSn : (A + B).Nonempty := hAn.add hBn
  set T := insert γ1 (insert γ2 (A + B)) with hTdef
  have hTn : T.Nonempty := insert_nonempty _ _
  set HS := T.addStabSubgroup hTn
  have memH : ∀ {g}, g ∈ HS ↔ g ∈ T.addStab := fun {g} => mem_addStabSubgroup hTn
  have hTH : ∀ t ∈ T, ∀ h ∈ HS, t + h ∈ T := fun t ht h hh => by
    have := (mem_addStab' hTn).1 (memH.1 hh) t ht; rwa [add_comm] at this
  have hTm : ∀ t ∈ T, t ∈ A + B ∨ t = γ1 ∨ t = γ2 := by
    intro t ht; rcases mem_insert.1 ht with h | h
    · exact Or.inr (Or.inl h)
    · rcases mem_insert.1 h with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
  have hST : A + B ⊆ T := fun z hz => mem_insert_of_mem (mem_insert_of_mem hz)
  have hγ1T : γ1 ∈ T := mem_insert_self _ _
  have hγ2T : γ2 ∈ T := mem_insert_of_mem (mem_insert_self _ _)
  have hTc : T.card = (A + B).card + 2 := by
    rw [hTdef, card_insert_of_notMem (by simp [h12, h1]), card_insert_of_notMem h2]
  obtain ⟨g, hgT, hg0⟩ : ∃ g ∈ T.addStab, g ≠ 0 := by
    unfold Ape at hT; push Not at hT; exact hT
  have hgH : g ∈ HS := memH.2 hgT
  have hHbot : HS ≠ ⊥ := fun h => hg0 (by
    have := hgH; rw [h, AddSubgroup.mem_bot] at this; exact this)
  -- (s1) each `γᵢ` has a representation modulo `HS`
  have hit : ∀ γ γ' : G, γ ∉ A + B → γ ∈ T → (∀ t ∈ T, t ∈ A + B ∨ t = γ ∨ t = γ') →
      ∃ a ∈ A, ∃ b ∈ B, a + b - γ ∈ HS := by
    intro γ γ' hγS hγT hTm'
    by_contra hall; push Not at hall
    have hgg : γ + g = γ' := by
      rcases hTm' _ (hTH γ hγT g hgH) with h | h | h
      · obtain ⟨a, ha, b, hb, e⟩ := mem_add.1 h
        exact absurd (by rw [e, show γ + g - γ = g by abel]; exact hgH) (hall a ha b hb)
      · exact absurd (by simpa using h) hg0
      · exact h
    apply hHbot
    refine bot_of_ape hSn hap (fun s hs h hh => ?_)
    rcases hTm' _ (hTH s (hST hs) h hh) with h' | h' | h'
    · exact h'
    · exfalso; obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs
      apply hall a ha b hb
      have := HS.neg_mem hh
      rwa [show -h = a + b - γ by rw [← h']; abel] at this
    · exfalso; obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs
      apply hall a ha b hb
      have := HS.sub_mem hgH hh
      rwa [show g - h = a + b - γ by
        rw [← sub_eq_zero, show g - h - (a + b - γ) = (γ + g) - (a + b + h) by abel, hgg, h',
          sub_self]] at this
  have hTm1 : ∀ t ∈ T, t ∈ A + B ∨ t = γ1 ∨ t = γ2 := hTm
  have hTm2 : ∀ t ∈ T, t ∈ A + B ∨ t = γ2 ∨ t = γ1 := fun t ht => by
    rcases hTm t ht with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  obtain ⟨a1, ha1, b1, hb1, hab1⟩ := hit γ1 γ2 h1 hγ1T hTm1
  obtain ⟨a2, ha2, b2, hb2, hab2⟩ := hit γ2 γ1 h2 hγ2T hTm2
  -- (s2) the extension `X + Y = T`
  have hal : (γ1 - b1) - a1 ∈ HS := by
    have := HS.neg_mem hab1; rwa [show -(a1 + b1 - γ1) = γ1 - b1 - a1 by abel] at this
  have hbe : (γ2 - a2) - b2 ∈ HS := by
    have := HS.neg_mem hab2; rwa [show -(a2 + b2 - γ2) = γ2 - a2 - b2 by abel] at this
  have hxA : (γ1 - b1) ∉ A := fun h => h1 (by
    have := add_mem_add h hb1; rwa [show γ1 - b1 + b1 = γ1 by abel] at this)
  have hyB : (γ2 - a2) ∉ B := fun h => h2 (by
    have := add_mem_add ha2 h; rwa [show a2 + (γ2 - a2) = γ2 by abel] at this)
  have hXY : insert (γ1 - b1) A + insert (γ2 - a2) B = T := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hz
      rcases mem_insert.1 hu with hu | hu <;> rcases mem_insert.1 hv with hv | hv
      · rw [hu, hv]
        have := hTH _ (hST (add_mem_add ha1 hb2)) _ (HS.add_mem hal hbe)
        rwa [show a1 + b2 + (((γ1 - b1) - a1) + ((γ2 - a2) - b2)) = (γ1 - b1) + (γ2 - a2) by abel] at this
      · rw [hu]
        have := hTH _ (hST (add_mem_add ha1 hv)) _ hal
        rwa [show a1 + v + ((γ1 - b1) - a1) = (γ1 - b1) + v by abel] at this
      · rw [hv]
        have := hTH _ (hST (add_mem_add hu hb2)) _ hbe
        rwa [show u + b2 + ((γ2 - a2) - b2) = u + (γ2 - a2) by abel] at this
      · exact hST (add_mem_add hu hv)
    · intro z hz
      rcases hTm z hz with h | h | h
      · exact add_subset_add (subset_insert _ _) (subset_insert _ _) h
      · rw [h]; exact mem_add.2 ⟨(γ1 - b1), mem_insert_self _ _, b1, mem_insert_of_mem hb1, by abel⟩
      · rw [h]; exact mem_add.2 ⟨a2, mem_insert_of_mem ha2, (γ2 - a2), mem_insert_self _ _, by abel⟩
  -- `HS = ⊤` forces `T = univ`
  have hTuniv : HS = ⊤ → ∀ z, z ∈ T := by
    intro htop z
    obtain ⟨t, ht⟩ := hTn
    have := hTH t ht (z - t) (by rw [htop]; trivial)
    rwa [show t + (z - t) = z by abel] at this
  have topcase : HS = ⊤ → E16 A B := by
    intro htop
    refine near2_top hc hnA h1 h2 h12 (fun z => hTm z (hTuniv htop z))
  -- (s3) a second hole of `A`
  obtain ⟨w2, hw2H, hw2A, hw2al⟩ : ∃ z ∈ A + fs HS, z ∉ A ∧ z ≠ (γ1 - b1) := by
    by_contra hno; push Not at hno
    have hq : QStab HS A := ⟨(γ1 - b1), fun x hx hxal h hh => by
      by_contra hn
      have := hno (x + h) (mem_add.2 ⟨x, hx, h, mem_fs.2 hh, rfl⟩) hn
      apply hxal
      have := HS.neg_mem hh
      rwa [show -h = x - (γ1 - b1) by rw [← ‹x + h = γ1 - b1›]; abel] at this⟩
    obtain ⟨w, hw⟩ := inCoset_of_notqp hHbot hq hqA
    have htop : HS = ⊤ := by
      rw [eq_top_iff, ← hgA]
      apply clo_le; intro x hx x' hx'
      have := HS.sub_mem (hw x' hx') (hw x hx)
      rwa [show x' - w - (x - w) = x' - x by abel] at this
    have hall : (univ : Finset G) ⊆ insert (γ1 - b1) A := by
      intro z _
      obtain ⟨a, ha⟩ := hAn
      have hz : z ∈ A + fs HS := mem_add.2 ⟨a, ha, z - a, mem_fs.2 (by rw [htop]; trivial),
        by abel⟩
      by_cases hzA : z ∈ A
      · exact mem_insert_of_mem hzA
      · rw [hno z hz hzA]; exact mem_insert_self _ _
    have h3 := card_le_card hall
    have h4 : T = univ := eq_univ_of_forall (hTuniv htop)
    rw [card_insert_of_notMem hxA, card_univ] at h3
    rw [h4, card_univ] at hTc
    have := card_pos.2 hBn
    omega
  -- (s4) counting holes: `|A + H| + |B + H| = |A| + |B| + 2 + |H|`
  have hKfs : T.addStab = fs HS := by ext z; rw [mem_fs, memH]
  have hρ : (A + fs HS).card + (B + fs HS).card = A.card + B.card + 2 + (fs HS).card := by
    set X' := insert w2 (insert (γ1 - b1) A)
    have hw2X : w2 ∉ insert (γ1 - b1) A := by
      rw [mem_insert]; push Not; exact ⟨hw2al, hw2A⟩
    have hX'Y : X' + insert (γ2 - a2) B = T := by
      apply Subset.antisymm
      · intro z hz
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hz
        rcases mem_insert.1 hu with hu | hu
        · obtain ⟨a, ha, k, hk, e⟩ := mem_add.1 hw2H
          rw [hu, ← e]
          have := hTH _ (by rw [← hXY]; exact add_mem_add (mem_insert_of_mem ha) hv) k
            (mem_fs.1 hk)
          rwa [show a + v + k = a + k + v by abel] at this
        · rw [← hXY]; exact add_mem_add hu hv
      · rw [← hXY]; exact add_subset_add_right (subset_insert _ _)
    have kn := add_kneser X' (insert (γ2 - a2) B)
    rw [hX'Y] at kn
    have eA : X' + T.addStab = A + T.addStab := by
      apply Subset.antisymm
      · intro z hz
        obtain ⟨u, hu, k, hk, rfl⟩ := mem_add.1 hz
        rcases mem_insert.1 hu with hu | hu
        · obtain ⟨a, ha, k0, hk0, e⟩ := mem_add.1 hw2H
          rw [hu, ← e, hKfs] at *
          exact mem_add.2 ⟨a, ha, k0 + k, mem_fs.2 (HS.add_mem (mem_fs.1 hk0) (mem_fs.1 hk)),
            by abel⟩
        · rcases mem_insert.1 hu with hu | hu
          · rw [hu]
            rw [hKfs] at hk ⊢
            exact mem_add.2 ⟨a1, ha1, ((γ1 - b1) - a1) + k, mem_fs.2 (HS.add_mem hal (mem_fs.1 hk)),
              by abel⟩
          · exact add_mem_add hu hk
      · exact add_subset_add_right (fun x hx => mem_insert_of_mem (mem_insert_of_mem hx))
    have eB : insert (γ2 - a2) B + T.addStab = B + T.addStab := by
      apply Subset.antisymm
      · intro z hz
        obtain ⟨u, hu, k, hk, rfl⟩ := mem_add.1 hz
        rcases mem_insert.1 hu with hu | hu
        · rw [hu]
          rw [hKfs] at hk ⊢
          exact mem_add.2 ⟨b2, hb2, ((γ2 - a2) - b2) + k, mem_fs.2 (HS.add_mem hbe (mem_fs.1 hk)),
            by abel⟩
        · exact add_mem_add hu hk
      · exact add_subset_add_right (subset_insert _ _)
    rw [eA, eB] at kn
    have dA := card_addStab_dvd hTn A
    have dB := card_addStab_dvd hTn B
    have dT := card_addStab_dvd hTn T
    rw [add_addStab] at dT
    have sX := card_le_card (subset_add_addStab (X := X') hTn)
    have sY := card_le_card (subset_add_addStab (X := insert (γ2 - a2) B) hTn)
    rw [eA] at sX; rw [eB] at sY
    have cX : X'.card = A.card + 2 := by
      rw [card_insert_of_notMem hw2X, card_insert_of_notMem hxA]
    have cY : (insert (γ2 - a2) B).card = B.card + 1 := card_insert_of_notMem hyB
    obtain ⟨u, hu⟩ := dA; obtain ⟨v, hv⟩ := dB; obtain ⟨w, hw⟩ := dT
    have hKpos : 0 < T.addStab.card := card_pos.2 (addStab_nonempty hTn)
    rw [hu, hv, hw] at kn
    rw [hu] at sX; rw [hv] at sY
    have h5 : w < u + v := by
      have : T.addStab.card * w < T.addStab.card * (u + v) := by rw [mul_add]; omega
      exact Nat.lt_of_mul_lt_mul_left this
    have h6 : u + v ≤ w + 1 := by
      have : T.addStab.card * (u + v) ≤ T.addStab.card * (w + 1) := by
        rw [mul_add, mul_add, mul_one]; exact kn
      exact Nat.le_of_mul_le_mul_left this hKpos
    have h7 : u + v = w + 1 := by omega
    rw [← hKfs, hu, hv]
    have : T.addStab.card * u + T.addStab.card * v = T.addStab.card * w + T.addStab.card := by
      rw [← mul_add, h7, mul_add, mul_one]
    omega
  -- (s5) bad pairs
  set bad : G → G → Prop := fun x y => x + y - γ1 ∈ HS ∨ x + y - γ2 ∈ HS with hbad
  have hbadle : ∀ x ∈ A, ∀ y ∈ B, bad x y →
      (A.filter (fun z => z - x ∈ HS)).card + (B.filter (fun z => z - y ∈ HS)).card ≤
        (fs HS).card := by
    intro x hx y hy hxy
    by_contra hlt; push Not at hlt
    have key : ∀ γ, γ ∉ A + B → x + y - γ ∈ HS → False := by
      intro γ hγ hxyγ
      obtain ⟨u, hu, v, hv, e⟩ := pigeon (X := A.filter (fun z => z - x ∈ HS))
        (Y := B.filter (fun z => z - y ∈ HS)) (a := x) (b := y) (z := γ)
        (fun u hu => (mem_filter.1 hu).2) (fun v hv => (mem_filter.1 hv).2)
        (by have := HS.neg_mem hxyγ; rwa [neg_sub] at this) hlt
      exact hγ (by rw [← e]; exact add_mem_add (mem_filter.1 hu).1 (mem_filter.1 hv).1)
    rcases hxy with h | h
    · exact key γ1 h1 h
    · exact key γ2 h2 h
  -- (s6) all bad pairs in one coset on one side ⇒ `HS = ⊤`
  by_cases hAc : ∃ a0, ∀ x ∈ A, ∀ y ∈ B, bad x y → x - a0 ∈ HS
  · obtain ⟨a0, ha0⟩ := hAc
    apply topcase
    have hq : QStab HS A := ⟨a0, fun x hx hxa h hh => by
      by_contra hn
      obtain ⟨y, hy, hxy⟩ := hnA _ hn
      have hm : x + y + h ∈ T := hTH _ (hST (add_mem_add hx hy)) h hh
      rw [show x + y + h = x + h + y by abel] at hm
      apply hxa; apply ha0 x hx y hy
      rcases hTm _ hm with h' | h' | h'
      · exact absurd h' hxy
      · left; have := HS.neg_mem hh; rwa [show -h = x + y - γ1 by rw [← h']; abel] at this
      · right; have := HS.neg_mem hh; rwa [show -h = x + y - γ2 by rw [← h']; abel] at this⟩
    obtain ⟨w, hw⟩ := inCoset_of_notqp hHbot hq hqA
    rw [eq_top_iff, ← hgA]
    apply clo_le; intro x hx x' hx'
    have := HS.sub_mem (hw x' hx') (hw x hx)
    rwa [show x' - w - (x - w) = x' - x by abel] at this
  by_cases hBc : ∃ b0, ∀ x ∈ A, ∀ y ∈ B, bad x y → y - b0 ∈ HS
  · obtain ⟨b0, hb0⟩ := hBc
    apply topcase
    have hq : QStab HS B := ⟨b0, fun y hy hyb h hh => by
      by_contra hn
      obtain ⟨x, hx, hxy⟩ := hnB _ hn
      have hm : x + y + h ∈ T := hTH _ (hST (add_mem_add hx hy)) h hh
      rw [show x + y + h = y + h + x by abel] at hm
      apply hyb; apply hb0 x hx y hy
      rcases hTm _ hm with h' | h' | h'
      · exact absurd (by rw [add_comm B A]; exact h') hxy
      · left; have := HS.neg_mem hh; rwa [show -h = x + y - γ1 by rw [← h']; abel] at this
      · right; have := HS.neg_mem hh; rwa [show -h = x + y - γ2 by rw [← h']; abel] at this⟩
    obtain ⟨w, hw⟩ := inCoset_of_notqp hHbot hq hqB
    rw [eq_top_iff, ← hgB]
    apply clo_le; intro x hx x' hx'
    have := HS.sub_mem (hw x' hx') (hw x hx)
    rwa [show x' - w - (x - w) = x' - x by abel] at this
  -- two bad pairs differing in both coordinates
  push Not at hAc hBc
  obtain ⟨a, ha, b, hb, a', ha', b', hb', hab, hab', haa, hbb⟩ : ∃ a ∈ A, ∃ b ∈ B, ∃ a' ∈ A,
      ∃ b' ∈ B, bad a b ∧ bad a' b' ∧ a - a' ∉ HS ∧ b - b' ∉ HS := by
    obtain ⟨x, hx, y, hy, hxy, hxa⟩ := hAc a1
    by_cases hyb : y - b1 ∈ HS
    · obtain ⟨x', hx', y', hy', hxy', hyb'⟩ := hBc b1
      by_cases hxa' : x' - a1 ∈ HS
      · refine ⟨x, hx, y, hy, x', hx', y', hy', hxy, hxy', fun h => hxa ?_, fun h => hyb' ?_⟩
        · have := HS.add_mem h hxa'; rwa [show x - x' + (x' - a1) = x - a1 by abel] at this
        · have := HS.sub_mem hyb h; rwa [show y - b1 - (y - y') = y' - b1 by abel] at this
      · refine ⟨a1, ha1, b1, hb1, x', hx', y', hy', Or.inl hab1, hxy', fun h => hxa' ?_,
          fun h => hyb' ?_⟩
        · have := HS.neg_mem h; rwa [neg_sub] at this
        · have := HS.neg_mem h; rwa [neg_sub] at this
    · refine ⟨a1, ha1, b1, hb1, x, hx, y, hy, Or.inl hab1, hxy, fun h => hxa ?_, fun h => hyb ?_⟩
      · have := HS.neg_mem h; rwa [neg_sub] at this
      · have := HS.neg_mem h; rwa [neg_sub] at this
  -- `|HS| = 2`
  have hlbA := holes_lb (H := HS) (A := A) (R := {a, a'})
    (by intro z hz; rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
    (by intro r hr r' hr' hrr
        rw [mem_insert, mem_singleton] at hr hr'
        rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl
        · rfl
        · exact absurd hrr haa
        · exact absurd (by have := HS.neg_mem hrr; rwa [neg_sub] at this) haa
        · rfl)
  have hlbB := holes_lb (H := HS) (A := B) (R := {b, b'})
    (by intro z hz; rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
    (by intro r hr r' hr' hrr
        rw [mem_insert, mem_singleton] at hr hr'
        rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl
        · rfl
        · exact absurd hrr hbb
        · exact absurd (by have := HS.neg_mem hrr; rwa [neg_sub] at this) hbb
        · rfl)
  have hane : a ≠ a' := fun h => haa (by rw [h, sub_self]; exact HS.zero_mem)
  have hbne : b ≠ b' := fun h => hbb (by rw [h, sub_self]; exact HS.zero_mem)
  rw [card_pair hane, sum_pair hane] at hlbA
  rw [card_pair hbne, sum_pair hbne] at hlbB
  have q1 := hbadle a ha b hb hab
  have q2 := hbadle a' ha' b' hb' hab'
  have hK2 : (fs HS).card = 2 := by
    have h2le : 2 ≤ (fs HS).card := by
      have : ({0, g} : Finset G) ⊆ fs HS := by
        intro z hz; rw [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_fs.2 HS.zero_mem
        · exact mem_fs.2 hgH
      have := card_le_card this
      rwa [card_pair (Ne.symm hg0)] at this
    omega
  have hHg : ∀ h ∈ HS, h = 0 ∨ h = g := by
    have hfs : fs HS = {0, g} := (eq_of_subset_of_card_le (s := {0, g}) (fun z hz => by
      rw [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_fs.2 HS.zero_mem
      · exact mem_fs.2 hgH) (by rw [hK2, card_pair (Ne.symm hg0)])).symm
    intro h hh
    have hm : h ∈ fs HS := mem_fs.2 hh
    rw [hfs, mem_insert, mem_singleton] at hm; exact hm
  have hg2 : g + g = 0 := by
    rcases hHg _ (HS.add_mem hgH hgH) with h | h
    · exact h
    · exact absurd (by rwa [add_eq_right] at h) hg0
  -- `γ1 ≢ γ2`
  have hγγ : γ2 - γ1 ∉ HS := by
    intro hγ
    have hγg : γ2 - γ1 = g := (hHg _ hγ).resolve_left (fun h => h12 (by
      rw [sub_eq_zero] at h; exact h.symm))
    apply hHbot
    refine bot_of_ape hSn hap (fun s hs h hh => ?_)
    rcases hHg h hh with hh0 | hhg
    · rwa [hh0, add_zero]
    · rw [hhg]
      rcases hTm _ (hTH s (hST hs) _ hgH) with h' | h' | h'
      · exact h'
      · exfalso; apply h2
        rw [show γ2 = s by rw [← sub_eq_zero, show γ2 - s = (γ2 - γ1) - g + (γ1 - (s + g)) + (g + g)
          by abel, hγg, h', sub_self, sub_self, hg2]; simp]
        exact hs
      · exfalso; apply h1
        rw [show γ1 = s by rw [← sub_eq_zero, show γ1 - s = g - (γ2 - γ1) + (γ2 - (s + g))
          by abel, hγg, h', sub_self, sub_self, add_zero]]
        exact hs
  -- every bad pair lies over `{a, a'} × {b, b'}`
  have hcA : ∀ x ∈ A, ∀ y ∈ B, bad x y → x - a ∈ HS ∨ x - a' ∈ HS := by
    intro x hx y hy hxy
    by_contra hn; push Not at hn
    have h3 := holes_lb (H := HS) (A := A) (R := {a, a', x})
      (by intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption)
      (by intro r hr r' hr' hrr
          simp only [mem_insert, mem_singleton] at hr hr'
          rcases hr with rfl | rfl | rfl <;> rcases hr' with rfl | rfl | rfl
          all_goals first
            | rfl
            | exact absurd hrr haa
            | exact absurd (by have := HS.neg_mem hrr; rwa [neg_sub] at this) haa
            | exact absurd hrr hn.1
            | exact absurd (by have := HS.neg_mem hrr; rwa [neg_sub] at this) hn.1
            | exact absurd hrr hn.2
            | exact absurd (by have := HS.neg_mem hrr; rwa [neg_sub] at this) hn.2)
    have hxa : x ≠ a := fun h => hn.1 (by rw [h, sub_self]; exact HS.zero_mem)
    have hxa' : x ≠ a' := fun h => hn.2 (by rw [h, sub_self]; exact HS.zero_mem)
    rw [card_insert_of_notMem (by simp [hane, Ne.symm hxa]), card_pair hxa'.symm,
      sum_insert (by simp [hane, Ne.symm hxa]), sum_pair hxa'.symm] at h3
    have q3 := hbadle x hx y hy hxy
    have hy1 : 1 ≤ (B.filter (fun z => z - y ∈ HS)).card :=
      card_pos.2 ⟨y, mem_filter.2 ⟨hy, by rw [sub_self]; exact HS.zero_mem⟩⟩
    omega
  have hcB : ∀ x ∈ A, ∀ y ∈ B, bad x y → y - b ∈ HS ∨ y - b' ∈ HS := by
    intro x hx y hy hxy
    by_contra hn; push Not at hn
    have h3 := holes_lb (H := HS) (A := B) (R := {b, b', y})
      (by intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption)
      (by intro r hr r' hr' hrr
          simp only [mem_insert, mem_singleton] at hr hr'
          rcases hr with rfl | rfl | rfl <;> rcases hr' with rfl | rfl | rfl
          all_goals first
            | rfl
            | exact absurd hrr hbb
            | exact absurd (by have := HS.neg_mem hrr; rwa [neg_sub] at this) hbb
            | exact absurd hrr hn.1
            | exact absurd (by have := HS.neg_mem hrr; rwa [neg_sub] at this) hn.1
            | exact absurd hrr hn.2
            | exact absurd (by have := HS.neg_mem hrr; rwa [neg_sub] at this) hn.2)
    have hyb : y ≠ b := fun h => hn.1 (by rw [h, sub_self]; exact HS.zero_mem)
    have hyb' : y ≠ b' := fun h => hn.2 (by rw [h, sub_self]; exact HS.zero_mem)
    rw [card_insert_of_notMem (by simp [hbne, Ne.symm hyb]), card_pair hyb'.symm,
      sum_insert (by simp [hbne, Ne.symm hyb]), sum_pair hyb'.symm] at h3
    have q3 := hbadle x hx y hy hxy
    have hx1 : 1 ≤ (A.filter (fun z => z - x ∈ HS)).card :=
      card_pos.2 ⟨x, mem_filter.2 ⟨hx, by rw [sub_self]; exact HS.zero_mem⟩⟩
    omega
  -- the final case analysis, with the colour of `(a, b)` first
  rcases hab with hab | hab
  · exact near2_core hc hST hTm1 hTH h1 h2 hγγ hg0 hHg hgH ha ha' hb hb' haa hbb hab hab'
      (fun x hx y hy h => hcA x hx y hy h) (fun x hx y hy h => hcB x hx y hy h)
      (hit γ2 γ1 h2 hγ2T hTm2)
  · have hγγ' : γ1 - γ2 ∉ HS := fun h => hγγ (by have := HS.neg_mem h; rwa [neg_sub] at this)
    exact near2_core hc hST hTm2 hTH h2 h1 hγγ' hg0 hHg hgH ha ha' hb hb' haa hbb hab
      (hab'.symm) (fun x hx y hy h => hcA x hx y hy h.symm) (fun x hx y hy h => hcB x hx y hy h.symm)
      (hit γ1 γ2 h1 hγ1T hTm1)

end BridgePlan.Cited.G41
