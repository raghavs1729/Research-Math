import P.Bridge.Cited.G41Case1a
import P.Bridge.Cited.G41CoreF
import P.Bridge.Cited.G41L410

/-!
# Case 1 of the e-transform step (arXiv:0710.1041v1, pp. 34–36)

`case1 : L410Stmt → Case1Stmt`, `case1s : Case1Stmt` (with the proved `l410`). After replacing `B` by `e + B` the e-transform is `U = A ∪ B`, `I = A ∩ B`;
`K` is the stabilizer of `T = U + I` (`≠ ⊥`), and `I` is `K`-periodic (`case1_step1`).

* `part_meet`: a `K`-coset partially filled by `B` meets `A` (and conversely): otherwise Kneser for `U + I`
  makes `A + B` quasi-periodic (source, (44), (45) and the paragraph after them);
* `diff_shift`: maximality of `e`: if `a ∈ A` lies in a partial coset, `b ∈ B`, `a − b ∈ K`, then
  `(a − b) + B ⊆ A` (source, (a), (b), (c));
* `part_single`: a partial coset of `B` contains one point of `B` (otherwise `A` is periodic);
* `case1_two`: if `A` has two partial cosets then (46) gives `|K| = 2` and two holes in `A + B`, against
  `DP3 (A + B)`. All partial cosets of `A` have the same number of elements, so Proposition 4.9 is not
  needed here, and two partial cosets suffice (the source has at least three).

The helper lemmas are in the namespace `G41.Cs1` (`G41Main` has its own `eAB_sub`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.G41

namespace Cs1

open Trio
open scoped Classical

set_option linter.unusedSectionVars false

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Filling one coset. -/
theorem card_fill (K : AddSubgroup G) (c : G) (X : Finset G) :
    (X ∪ (c +ᵥ fs K)).card + (cos K c X).card = X.card + (fs K).card := by
  have h := card_union_add_card_inter X (c +ᵥ fs K)
  have e : X ∩ (c +ᵥ fs K) = cos K c X := by
    ext x; rw [mem_inter, mem_coset, mem_cos]
  rw [e, card_coset] at h; exact h

/-- The data of Case 1 after the translation of `B` by `e`; symmetric in `A`, `B` (`swap`). -/
structure C1 (A B : Finset G) (K : AddSubgroup G) : Prop where
  hc : (A + B).card = A.card + B.card
  hnA : NonExt A B
  hnB : NonExt B A
  hqS : ¬ QP (A + B)
  hI : (A ∩ B).Nonempty
  hIp : ∀ x ∈ A ∩ B, ∀ h ∈ K, x + h ∈ A ∩ B
  hK : K ≠ ⊥
  hT : ∀ t ∈ (A ∪ B) + (A ∩ B), ∀ h ∈ K, t + h ∈ (A ∪ B) + (A ∩ B)
  hkn : ((A ∪ B) + fs K).card + (A ∩ B).card ≤ ((A ∪ B) + (A ∩ B)).card + (fs K).card

namespace C1

variable {A B : Finset G} {K : AddSubgroup G}

theorem swap (h : C1 A B K) : C1 B A K where
  hc := by rw [add_comm]; have := h.hc; omega
  hnA := h.hnB
  hnB := h.hnA
  hqS := by rw [add_comm]; exact h.hqS
  hI := by rw [inter_comm]; exact h.hI
  hIp := by rw [inter_comm]; exact h.hIp
  hK := h.hK
  hT := by rw [inter_comm, union_comm]; exact h.hT
  hkn := by rw [inter_comm, union_comm]; exact h.hkn

theorem T_sub : (A ∪ B) + (A ∩ B) ⊆ A + B := by
  intro z hz
  obtain ⟨u, hu, i, hi, rfl⟩ := mem_add.1 hz
  obtain ⟨hiA, hiB⟩ := mem_inter.1 hi
  rcases mem_union.1 hu with hu | hu
  · exact add_mem_add hu hiB
  · rw [add_comm u i]; exact add_mem_add hiA hu

/-- Moving by `K` keeps the outside of `T` outside. -/
theorem notT (h : C1 A B K) {s t : G} (hs : s ∉ A + B) (hst : s - t ∈ K) :
    t ∉ (A ∪ B) + (A ∩ B) := fun ht => hs (T_sub (by
  have := h.hT t ht _ hst; rwa [show t + (s - t) = s by abel] at this))

/-- A set in one coset outside `T`, together with `T`: count, and equality is quasi-periodic. -/
theorem extra (h : C1 A B K) {X : Finset G} {c : G} (hX : X ⊆ A + B) (hXc : ∀ x ∈ X, x - c ∈ K)
    (hd : ∀ x ∈ X, x ∉ (A ∪ B) + (A ∩ B)) (hne : X.Nonempty) :
    ((A ∪ B) + (A ∩ B)).card + X.card < (A + B).card := by
  have hdis : Disjoint ((A ∪ B) + (A ∩ B)) X := disjoint_right.2 fun x hx => hd x hx
  have hsub : ((A ∪ B) + (A ∩ B)) ∪ X ⊆ A + B := union_subset T_sub hX
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdis] at hle
  refine lt_of_le_of_ne hle fun heq => h.hqS ?_
  have hS : ((A ∪ B) + (A ∩ B)) ∪ X = A + B :=
    eq_of_subset_of_card_le hsub (by rw [card_union_of_disjoint hdis]; omega)
  obtain ⟨i, hi⟩ := h.hI
  have hiT : i + i ∈ (A ∪ B) + (A ∩ B) := add_mem_add (mem_union_left _ (mem_inter.1 hi).1) hi
  obtain ⟨x, hx⟩ := hne
  refine ⟨K, h.hK, c, fun s hs hsc k hk => ?_, i + i, T_sub hiT, fun hic => ?_⟩
  · rw [← hS] at hs
    rcases mem_union.1 hs with hs | hs
    · exact T_sub (h.hT s hs k hk)
    · exact absurd (hXc s hs) hsc
  · apply hd x hx
    have := h.hT _ hiT _ (K.sub_mem (hXc x hx) hic)
    rwa [show i + i + (x - c - (i + i - c)) = x by abel] at this

/-- **Source, (44), (45)**: a coset partially filled by `B` meets `A`. -/
theorem part_meet (h : C1 A B K) {b k : G} (hb : b ∈ B) (hk : k ∈ K) (hbk : b + k ∉ B) :
    ∃ a ∈ A, a - b ∈ K := by
  by_contra hno
  push Not at hno
  obtain ⟨a, ha, hab⟩ := h.hnB _ hbk
  rw [add_comm B A] at hab
  have hX := h.extra (X := a +ᵥ cos K b B) (c := a + b)
    (by
      intro x hx; obtain ⟨y, hy, rfl⟩ := mem_vadd_finset.1 hx
      exact add_mem_add ha (mem_cos.1 hy).1)
    (by
      intro x hx; obtain ⟨y, hy, rfl⟩ := mem_vadd_finset.1 hx
      rw [vadd_eq_add, show a + y - (a + b) = y - b by abel]; exact (mem_cos.1 hy).2)
    (by
      intro x hx; obtain ⟨y, hy, rfl⟩ := mem_vadd_finset.1 hx
      refine h.notT hab ?_
      have := K.sub_mem hk (mem_cos.1 hy).2
      rwa [vadd_eq_add, show b + k + a - (a + y) = k - (y - b) by abel])
    ⟨a + b, mem_vadd_finset.2 ⟨b, mem_cos.2 ⟨hb, by simp⟩, rfl⟩⟩
  rw [card_vadd_finset] at hX
  have hf := card_fill K b (A ∪ B)
  have e : cos K b (A ∪ B) = cos K b B := by
    ext x; rw [mem_cos, mem_cos, mem_union]
    exact ⟨fun ⟨hx, hxb⟩ => ⟨hx.resolve_left fun hxA => hno x hxA hxb, hxb⟩,
      fun ⟨hx, hxb⟩ => ⟨Or.inr hx, hxb⟩⟩
  rw [e] at hf
  have hsub : (A ∪ B) ∪ (b +ᵥ fs K) ⊆ (A ∪ B) + fs K := by
    apply union_subset (subset_add_fs K _)
    intro x hx
    exact mem_add_fs.2 ⟨b, mem_union_right _ hb, mem_coset.1 hx⟩
  have h1 := card_le_card hsub
  have h2 := h.hkn
  have h3 := card_union_add_card_inter A B
  have h4 := h.hc
  omega

/-- A partial point of `A` is not in a coset met by `A ∩ B`. -/
theorem part_notI (h : C1 A B K) {a k x : G} (hk : k ∈ K) (hak : a + k ∉ A) (hx : x - a ∈ K) :
    x ∉ A ∩ B := fun hxI => hak (by
  have := h.hIp x hxI (k - (x - a)) (K.sub_mem hk hx)
  rw [show x + (k - (x - a)) = a + k by abel] at this
  exact (mem_inter.1 this).1)

/-- **Source, (a)–(c)**: maximality of the intersection. -/
theorem diff_shift (h : C1 A B K)
    (hmax : ∀ g : G, ((g +ᵥ B) ∩ A).card < B.card → ((g +ᵥ B) ∩ A).card ≤ (A ∩ B).card)
    {a b k : G} (ha : a ∈ A) (hk : k ∈ K) (hak : a + k ∉ A) (hb : b ∈ B) (hab : a - b ∈ K) :
    ∀ y ∈ B, a - b + y ∈ A := by
  have hsub : insert a (A ∩ B) ⊆ ((a - b) +ᵥ B) ∩ A := by
    intro x hx
    rw [mem_inter, mem_vadd']
    rcases mem_insert.1 hx with rfl | hx
    · exact ⟨by rw [show x - (x - b) = b by abel]; exact hb, ha⟩
    · have := h.hIp x hx _ (K.neg_mem hab)
      rw [show x + -(a - b) = x - (a - b) by abel] at this
      exact ⟨(mem_inter.1 this).2, (mem_inter.1 hx).1⟩
  have h1 := card_le_card hsub
  rw [card_insert_of_notMem (h.part_notI hk hak (by simp))] at h1
  have h2 : B.card ≤ (((a - b) +ᵥ B) ∩ A).card := by
    by_contra hlt; have := hmax (a - b) (by omega); omega
  have h3 : ((a - b) +ᵥ B) ∩ A = (a - b) +ᵥ B :=
    eq_of_subset_of_card_le inter_subset_left (by rw [card_vadd_finset]; exact h2)
  intro y hy
  have : a - b + y ∈ ((a - b) +ᵥ B) ∩ A := by rw [h3]; exact mem_vadd_finset.2 ⟨y, hy, rfl⟩
  exact (mem_inter.1 this).2

/-- A coset partially filled by `B` meets `A` in a partial point. -/
theorem part_partner (h : C1 A B K) {b k : G} (hb : b ∈ B) (hk : k ∈ K) (hbk : b + k ∉ B) :
    ∃ a ∈ A, a - b ∈ K ∧ ∃ l ∈ K, a + l ∉ A := by
  obtain ⟨a, ha, hab⟩ := h.part_meet hb hk hbk
  refine ⟨a, ha, hab, ?_⟩
  by_contra hf; push Not at hf
  have hbA := hf _ (K.neg_mem hab)
  rw [show a + -(a - b) = b by abel] at hbA
  exact hbk (mem_inter.1 (h.hIp b (mem_inter.2 ⟨hbA, hb⟩) k hk)).2

/-- A partial coset of `B` has one point of `B`. -/
theorem part_single (h : C1 A B K) (hap : Ape (A + B))
    (hmax : ∀ g : G, ((g +ᵥ B) ∩ A).card < B.card → ((g +ᵥ B) ∩ A).card ≤ (A ∩ B).card)
    {b b' k : G} (hb : b ∈ B) (hk : k ∈ K) (hbk : b + k ∉ B) (hb' : b' ∈ B) (hbb : b' - b ∈ K) :
    b' = b := by
  obtain ⟨i, hi⟩ := h.hI
  have hAne : A.Nonempty := ⟨i, (mem_inter.1 hi).1⟩
  have hBne : B.Nonempty := ⟨i, (mem_inter.1 hi).2⟩
  have hAap : Ape A := ape_right hBne (by rwa [add_comm])
  suffices hg : b' - b ∈ A.addStab from sub_eq_zero.1 (hAap _ hg)
  rw [mem_addStab' hAne]
  intro a ha
  by_cases hf : ∀ l ∈ K, a + l ∈ A
  · rw [add_comm]; exact hf _ hbb
  push Not at hf
  obtain ⟨l, hl, hal⟩ := hf
  -- partner `y` of `a` in `B`, `d = a − y`
  obtain ⟨y, hy, hya⟩ := h.swap.part_meet ha hl hal
  have hay : a - y ∈ K := by
    have := K.neg_mem hya; rwa [show -(y - a) = a - y by abel] at this
  have h1 := h.diff_shift hmax ha hl hal hy hay
  -- `d + b'` is a partial point of `A`
  obtain ⟨a', ha', hab', l', hl', hal'⟩ := h.part_partner hb hk hbk
  have h2 : a - y + b' ∈ A := h1 b' hb'
  have h3 : a - y + b' - b ∈ K := by
    have := K.add_mem hay hbb; rwa [show a - y + (b' - b) = a - y + b' - b by abel] at this
  have h4 := h.diff_shift hmax h2 (k := a' + l' - (a - y + b'))
    (by
      have := K.sub_mem (K.add_mem hab' hl') h3
      rwa [show a' - b + l' - (a - y + b' - b) = a' + l' - (a - y + b') by abel] at this)
    (by rw [show a - y + b' + (a' + l' - (a - y + b')) = a' + l' by abel]; exact hal') hb h3 y hy
  rwa [show a - y + b' - b + y = b' - b + a by abel] at h4

/-- Partial cosets of `A` have at most as many points as any other partial coset. -/
theorem part_card_le (h : C1 A B K)
    (hmax : ∀ g : G, ((g +ᵥ B) ∩ A).card < B.card → ((g +ᵥ B) ∩ A).card ≤ (A ∩ B).card)
    {a a' l l' : G} (ha : a ∈ A) (hl : l ∈ K) (hal : a + l ∉ A) (ha' : a' ∈ A) (hl' : l' ∈ K)
    (hal' : a' + l' ∉ A) : (cos K a A).card ≤ (cos K a' A).card := by
  obtain ⟨y, hy, hya⟩ := h.swap.part_meet ha hl hal
  obtain ⟨y', hy', hya'⟩ := h.swap.part_meet ha' hl' hal'
  refine card_le_card_of_injOn (fun x => x - y + y') ?_ ?_
  · intro x hx
    obtain ⟨hxA, hxa⟩ := mem_cos.1 (mem_coe.1 hx)
    have hxy : x - y ∈ K := by
      have := K.sub_mem hxa hya; rwa [show x - a - (y - a) = x - y by abel] at this
    refine mem_coe.2 (mem_cos.2 ⟨?_, ?_⟩)
    · exact h.diff_shift hmax hxA (k := a + l - x)
        (by have := K.sub_mem hl hxa; rwa [show l - (x - a) = a + l - x by abel] at this)
        (by rwa [show x + (a + l - x) = a + l by abel]) hy hxy y' hy'
    · have := K.add_mem hxy hya'; rwa [show x - y + (y' - a') = x - y + y' - a' by abel] at this
  · intro x _ x' _ e
    have : x - y + y' = x' - y + y' := e
    simpa using this

/-- A coset not full in `A + B` comes from partial points. -/
theorem sum_part {a b k : G} (ha : a ∈ A) (hb : b ∈ B)
    (hs : a + b + k ∉ A + B) : a + k ∉ A ∧ b + k ∉ B :=
  ⟨fun hc => hs (by rw [show a + b + k = a + k + b by abel]; exact add_mem_add hc hb),
    fun hc => hs (by rw [show a + b + k = a + (b + k) by abel]; exact add_mem_add ha hc)⟩

/-- **Case 1, end**: two partial cosets of `A` are impossible. -/
theorem case1_two (h : C1 A B K) (hap : Ape (A + B)) (hdp : DP3 (A + B))
    (hmax : ∀ g : G, ((g +ᵥ B) ∩ A).card < B.card → ((g +ᵥ B) ∩ A).card ≤ (A ∩ B).card)
    {a1 a2 l1 l2 : G} (ha1 : a1 ∈ A) (hl1 : l1 ∈ K) (hal1 : a1 + l1 ∉ A) (ha2 : a2 ∈ A)
    (hl2 : l2 ∈ K) (hal2 : a2 + l2 ∉ A) (h12 : a2 - a1 ∉ K) : False := by
  obtain ⟨i, hi⟩ := id h.hI
  have hiT : i + i ∈ (A ∪ B) + (A ∩ B) := add_mem_add (mem_union_left _ (mem_inter.1 hi).1) hi
  have hSne : (A + B).Nonempty := ⟨_, T_sub hiT⟩
  -- two partial cosets of `A + B`
  obtain ⟨s1, hs1, k1, hk1, hsk1⟩ : ∃ s ∈ A + B, ∃ k ∈ K, s + k ∉ A + B := by
    by_contra hf; push Not at hf; exact h.hK (bot_of_ape hSne hap hf)
  obtain ⟨s2, hs2, h12s, k2, hk2, hsk2⟩ :
      ∃ s ∈ A + B, s - s1 ∉ K ∧ ∃ k ∈ K, s + k ∉ A + B := by
    by_contra hf; push Not at hf
    refine h.hqS ⟨K, h.hK, s1, hf, i + i, T_sub hiT, fun hc => ?_⟩
    refine h.notT hsk1 (t := i + i) ?_ hiT
    have := K.sub_mem hk1 hc
    rwa [show k1 - (i + i - s1) = s1 + k1 - (i + i) by abel] at this
  -- each of them has at least `|D|` points, `D` a partial coset of `A`
  set m := (cos K a1 A).card with hm
  have big : ∀ s ∈ A + B, ∀ k ∈ K, s + k ∉ A + B → m ≤ (cos K s (A + B)).card := by
    intro s hs k hk hsk
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs
    obtain ⟨p1, -⟩ := sum_part ha hb hsk
    refine le_trans (h.part_card_le hmax ha1 hl1 hal1 ha hk p1) ?_
    refine card_le_card_of_injOn (fun x => x + b) ?_ (fun x _ x' _ e => by simpa using e)
    intro x hx
    obtain ⟨hxA, hxa⟩ := mem_cos.1 (mem_coe.1 hx)
    exact mem_coe.2 (mem_cos.2 ⟨add_mem_add hxA hb, by
      rwa [show x + b - (a + b) = x - a by abel]⟩)
  have b1 := big s1 hs1 k1 hk1 hsk1
  have b2 := big s2 hs2 k2 hk2 hsk2
  -- the two cosets lie outside `T`
  have dT : ∀ s k, k ∈ K → s + k ∉ A + B → ∀ x, x - s ∈ K → x ∉ (A ∪ B) + (A ∩ B) := by
    intro s k hk hsk x hx
    refine h.notT hsk ?_
    have := K.sub_mem hk hx; rwa [show k - (x - s) = s + k - x by abel] at this
  have hd1 : Disjoint ((A ∪ B) + (A ∩ B)) (cos K s1 (A + B)) :=
    disjoint_right.2 fun x hx => dT s1 k1 hk1 hsk1 x (mem_cos.1 hx).2
  have hd2 : Disjoint (((A ∪ B) + (A ∩ B)) ∪ cos K s1 (A + B)) (cos K s2 (A + B)) := by
    refine disjoint_right.2 fun x hx hx' => ?_
    rcases mem_union.1 hx' with hx' | hx'
    · exact dT s2 k2 hk2 hsk2 x (mem_cos.1 hx).2 hx'
    · apply h12s
      have := K.sub_mem (mem_cos.1 hx').2 (mem_cos.1 hx).2
      rwa [show x - s1 - (x - s2) = s2 - s1 by abel] at this
  have hsub : (((A ∪ B) + (A ∩ B)) ∪ cos K s1 (A + B)) ∪ cos K s2 (A + B) ⊆ A + B :=
    union_subset (union_subset T_sub cos_subset) cos_subset
  have hS := card_le_card hsub
  have hcard := card_union_of_disjoint hd2
  rw [card_union_of_disjoint hd1] at hcard
  -- holes of `A ∪ B` in the cosets of `a1`, `a2`
  have hole : ∀ a ∈ A, ∀ l ∈ K, a + l ∉ A → (cos K a (A ∪ B)).card ≤ m + 1 := by
    intro a ha l hl hal
    obtain ⟨y, hy, hya⟩ := h.swap.part_meet ha hl hal
    have hyp : ∃ k ∈ K, y + k ∉ B := by
      by_contra hf; push Not at hf
      have haB := hf _ (K.neg_mem hya)
      rw [show y + -(y - a) = a by abel] at haB
      exact h.part_notI hl hal (x := a) (by simp) (mem_inter.2 ⟨ha, haB⟩)
    obtain ⟨k, hk, hyk⟩ := hyp
    have hs : cos K a (A ∪ B) ⊆ insert y (cos K a A) := by
      intro x hx
      obtain ⟨hxU, hxa⟩ := mem_cos.1 hx
      rcases mem_union.1 hxU with hxA | hxB
      · exact mem_insert_of_mem (mem_cos.2 ⟨hxA, hxa⟩)
      · rw [h.part_single hap hmax hy hk hyk hxB (by
          have := K.sub_mem hxa hya; rwa [show x - a - (y - a) = x - y by abel] at this)]
        exact mem_insert_self _ _
    have := card_le_card hs
    have := card_insert_le y (cos K a A)
    have := h.part_card_le hmax ha hl hal ha1 hl1 hal1
    omega
  have u1 := hole a1 ha1 l1 hl1 hal1
  have u2 := hole a2 ha2 l2 hl2 hal2
  have us := card_split_two (H := K) (A ∪ B) h12
  have uf := card_two_cos (H := K) (X := A ∪ B) (mem_union_left _ ha1) (mem_union_left _ ha2) h12 0
    (Or.inl rfl)
  -- `1 ≤ m < |K|`
  have m1 : 1 ≤ m := card_pos.2 ⟨a1, mem_cos.2 ⟨ha1, by simp⟩⟩
  have m2 : m < (fs K).card := by
    rw [← card_coset K a1]
    refine card_lt_card ⟨fun x hx => mem_coset.2 (mem_cos.1 hx).2, fun hc => ?_⟩
    have := hc (mem_coset.2 (show a1 + l1 - a1 ∈ K by rwa [add_sub_cancel_left]))
    exact hal1 (mem_cos.1 this).1
  have hkn := h.hkn
  have hUI := card_union_add_card_inter A B
  have hc := h.hc
  have hK2 : (fs K).card = 2 := by omega
  have heq : (((A ∪ B) + (A ∩ B)) ∪ cos K s1 (A + B)) ∪ cos K s2 (A + B) = A + B :=
    eq_of_subset_of_card_le hsub (by omega)
  -- filling the two cosets makes `A + B` periodic
  have hf1 := card_fill K s1 (A + B)
  have hf2 := card_fill K s2 (A + B ∪ (s1 +ᵥ fs K))
  have hmono : (cos K s2 (A + B)).card ≤ (cos K s2 (A + B ∪ (s1 +ᵥ fs K))).card :=
    card_le_card fun x hx => mem_cos.2 ⟨mem_union_left _ (mem_cos.1 hx).1, (mem_cos.1 hx).2⟩
  have hST : A + B ⊆ A + B ∪ (s1 +ᵥ fs K) ∪ (s2 +ᵥ fs K) :=
    subset_union_left.trans subset_union_left
  have hA := hdp _ hST (by rw [card_sdiff_of_subset hST]; omega)
  refine h.hK (bot_of_ape (hSne.mono hST) hA fun s hs g hg => ?_)
  have full : ∀ c x, x - c ∈ K → x + g ∈ c +ᵥ fs K := fun c x hx => mem_coset.2 (by
    have := K.add_mem hx hg; rwa [show x - c + g = x + g - c by abel] at this)
  rcases mem_union.1 hs with hs | hs
  · rcases mem_union.1 hs with hs | hs
    · rw [← heq] at hs
      rcases mem_union.1 hs with hs | hs
      · rcases mem_union.1 hs with hs | hs
        · exact mem_union_left _ (mem_union_left _ (T_sub (h.hT s hs g hg)))
        · exact mem_union_left _ (mem_union_right _ (full s1 s (mem_cos.1 hs).2))
      · exact mem_union_right _ (full s2 s (mem_cos.1 hs).2)
    · exact mem_union_left _ (mem_union_right _ (full s1 s (mem_coset.1 hs)))
  · exact mem_union_right _ (full s2 s (mem_coset.1 hs))

end C1

/-- **Lemma 4.8**, for the sum: `A + B` is not quasi-periodic. -/
theorem sum_notqp {A B : Finset G} (h : Core A B) (hA3 : 3 ≤ A.card) (hB3 : 3 ≤ B.card) :
    ¬ QP (A + B) := by
  obtain ⟨-, -, hg, hq, -, -⟩ := core_facts h hA3 hB3
  rintro ⟨H, hH, x0, hf, s, hs, hsx⟩
  have hf' : ∀ x ∈ (A + B)ᶜ, x - x0 ∉ H → ∀ k ∈ H, x + k ∈ (A + B)ᶜ := by
    intro x hx hxx k hk
    rw [mem_compl] at hx ⊢
    intro hc
    apply hx
    have := hf _ hc (fun hc' => hxx (by
      have := H.sub_mem hc' hk; rwa [show x + k - x0 - k = x - x0 by abel] at this)) _ (H.neg_mem hk)
    rwa [show x + k + -k = x by abel] at this
  by_cases hex : ∃ x ∈ (A + B)ᶜ, x - x0 ∉ H
  · obtain ⟨x, hx, hxx⟩ := hex
    exact hq ⟨H, hH, x0, hf', x, hx, hxx⟩
  · push Not at hex
    have := top_of_gen hg hex
    exact hsx (by rw [this]; trivial)

theorem add_vadd_sum (e : G) (A B : Finset G) : A + (e +ᵥ B) = e +ᵥ (A + B) := by
  ext z; rw [mem_vadd', mem_add, mem_add]; constructor
  · rintro ⟨a, ha, y, hy, rfl⟩
    exact ⟨a, ha, y - e, mem_vadd'.1 hy, by abel⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨a, ha, e + b, mem_vadd'.2 (by simpa using hb), by
      rw [show a + (e + b) = a + b + e by abel, hab]; abel⟩

/-- `DP3` is translation invariant. -/
theorem dp3_vadd {S : Finset G} (e : G) (h : DP3 S) : DP3 (e +ᵥ S) := by
  intro T hT hc
  have h1 : S ⊆ -e +ᵥ T := by
    intro x hx
    rw [mem_vadd']; exact hT (mem_vadd'.2 (by rw [show x - -e - e = x by abel]; exact hx))
  have h2 : (-e +ᵥ T) \ S = -e +ᵥ (T \ (e +ᵥ S)) := by
    ext x; simp only [mem_sdiff, mem_vadd', show x - -e - e = x by abel]
  have h3 := h _ h1 (by rw [h2, card_vadd_finset]; exact hc)
  intro g hg
  rcases T.eq_empty_or_nonempty with h0 | h0
  · rw [h0] at hg; simp at hg
  refine h3 g ((mem_addStab' h0.vadd_finset).2 fun x hx => ?_)
  rw [mem_vadd'] at hx ⊢
  have := (mem_addStab' h0).1 hg _ hx
  rwa [show g + (x - -e) = g + x - -e by abel] at this

theorem ape_vadd {S : Finset G} (e : G) (hS : S.Nonempty) (h : Ape S) : Ape (e +ᵥ S) := by
  intro g hg
  refine h g ((mem_addStab' hS).2 fun x hx => ?_)
  have := (mem_addStab' hS.vadd_finset).1 hg (e + x) (mem_vadd'.2 (by simpa using hx))
  rw [mem_vadd'] at this
  rwa [show g + (e + x) - e = g + x by abel] at this

end Cs1

open Cs1 Trio Classical in
/-- **Case 1** (`Case1Stmt`). -/
theorem case1 (h410 : L410Stmt) : Case1Stmt := by
  intro G _ _ _ A B e hcore hB4 hBA _ hmax hne hper
  have hA3 : 3 ≤ A.card := by omega
  have hB3 : 3 ≤ B.card := by omega
  have hqS := sum_notqp hcore hA3 hB3
  obtain ⟨hc, hap, hnA, hnB, -, -, hdp⟩ := id hcore
  have hSne : (A + B).Nonempty := (card_pos.1 (by omega : 0 < A.card)).add (card_pos.1 (by omega))
  -- the stabilizer of `A(e) + B(e)`
  have hTne : (eA e A B + eB e A B).Nonempty := (hne.mono (fun x hx =>
    mem_union_right _ (mem_inter.1 hx).2 : eB e A B ⊆ eA e A B)).add hne
  set K := (eA e A B + eB e A B).addStabSubgroup hTne with hKdef
  have hfs : fs K = (eA e A B + eB e A B).addStab := by
    ext g; rw [mem_fs, hKdef, mem_addStabSubgroup]
  have hTp : ∀ t ∈ eA e A B + eB e A B, ∀ h ∈ K, t + h ∈ eA e A B + eB e A B := by
    intro t ht k hk
    rw [add_comm t k]
    exact (mem_addStab' hTne).1 (by rw [← hfs]; exact mem_fs.2 hk) t ht
  have hK : K ≠ ⊥ := by
    intro hb; apply hper; intro g hg
    rw [← hfs, mem_fs, hb, AddSubgroup.mem_bot] at hg; exact hg
  have hIp := case1_step1 hnA hnB hTp
  have hkn := add_kneser (eA e A B) (eB e A B)
  rw [← hfs] at hkn
  have hle := card_le_card (subset_add_fs K (eB e A B))
  -- translate `B` by `e`
  have eU : A ∪ (e +ᵥ B) = eA e A B := by rw [eA, union_comm]
  have eI : A ∩ (e +ᵥ B) = eB e A B := by rw [eB, inter_comm]
  have eS := add_vadd_sum e A B
  have hC : C1 A (e +ᵥ B) K :=
    { hc := by rw [eS, card_vadd_finset, card_vadd_finset]; exact hc
      hnA := by
        intro x hx
        obtain ⟨b, hb, hxb⟩ := hnA x hx
        refine ⟨e + b, mem_vadd'.2 (by simpa using hb), ?_⟩
        rw [eS, mem_vadd', show x + (e + b) - e = x + b by abel]; exact hxb
      hnB := by
        intro x hx
        rw [mem_vadd'] at hx
        obtain ⟨a, ha, hxa⟩ := hnB _ hx
        refine ⟨a, ha, ?_⟩
        rw [add_comm _ A, eS, mem_vadd', show x + a - e = x - e + a by abel, add_comm A B]; exact hxa
      hqS := by
        rw [eS]; intro hq; apply hqS
        have := qp_vadd (-e) hq; rwa [neg_vadd_vadd] at this
      hI := by rw [eI]; exact hne
      hIp := by rw [eI]; exact hIp
      hK := hK
      hT := by rw [eI, eU]; exact hTp
      hkn := by rw [eI, eU]; omega }
  have hmax' : ∀ g : G, ((g +ᵥ (e +ᵥ B)) ∩ A).card < (e +ᵥ B).card →
      ((g +ᵥ (e +ᵥ B)) ∩ A).card ≤ (A ∩ (e +ᵥ B)).card := by
    intro g
    rw [vadd_vadd, card_vadd_finset, eI]
    exact hmax.2 (g + e)
  have hap' : Ape (A + (e +ᵥ B)) := by rw [eS]; exact ape_vadd e hSne hap
  have hdp' : DP3 (A + (e +ᵥ B)) := by rw [eS]; exact dp3_vadd e hdp
  -- the periodic part of `A`
  set P := A.filter (fun a => ∀ h ∈ K, a + h ∈ A) with hP
  have hPp : ∀ x ∈ P, ∀ h ∈ K, x + h ∈ P := by
    intro x hx k hk
    obtain ⟨-, hf⟩ := mem_filter.1 hx
    refine mem_filter.2 ⟨hf k hk, fun l hl => ?_⟩
    rw [add_assoc]; exact hf _ (K.add_mem hk hl)
  have hPne : P.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, mem_filter.2 ⟨(mem_inter.1 hx).2, fun k hk => (mem_inter.1 (hIp x hx k hk)).2⟩⟩
  -- the partial points of `A` lie in one coset
  obtain ⟨a1, ha1⟩ : ∃ a1, ∀ x ∈ A, x ∉ P → x - a1 ∈ K := by
    by_cases hex : ∃ x ∈ A, x ∉ P
    · obtain ⟨a1, ha1, hp1⟩ := hex
      refine ⟨a1, fun x hx hxP => ?_⟩
      by_contra hxa
      have part : ∀ y ∈ A, y ∉ P → ∃ l ∈ K, y + l ∉ A := by
        intro y hy hyP; by_contra hf; push Not at hf; exact hyP (mem_filter.2 ⟨hy, hf⟩)
      obtain ⟨l1, hl1, hal1⟩ := part a1 ha1 hp1
      obtain ⟨l2, hl2, hal2⟩ := part x hx hxP
      exact hC.case1_two hap' hdp' hmax' ha1 hl1 hal1 hx hl2 hal2 hxa
    · push Not at hex; exact ⟨0, fun x hx hxP => absurd (hex x hx) hxP⟩
  exact (h410 G A B P K a1 a1 hcore hA3 hB3 hK hPne (filter_subset _ _) hPp
    fun x hx hxP => Or.inl (ha1 x hx hxP)).1

/-- **Case 1**, with Lemma 4.10 (`l410`) supplied. -/
theorem case1s : Case1Stmt := case1 l410

end BridgePlan.Cited.G41
