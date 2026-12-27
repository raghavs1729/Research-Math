import P.Bridge.Cited.KemPur
import P.Bridge.Cited.KemZ

/-!
# Towards `KemCore`: near sequences (Boothby–DeVos–Montejano, Section 7), first part

Cosets of a subgroup with cyclic quotient are the fibres of a surjective homomorphism
`φ : G →+ ZMod N`; an `R`-sequence of cosets is a set whose image is an interval `I x a`.

* `Near φ A x a` : `A` is a near sequence, nontrivial and proper: `φ(A) = I x a`, `2 ≤ a ≤ N − 2`,
  `|A| > (a − 1)|ker φ|`;
* `cov` : if `(A, B)` is critical, `A` near, and `φ(A) + φ(B)` is not everything, `φ(B)` is an interval
  (their Lemma 7.3, Claim 1);
* `middle`, `full73` (their Lemma 7.3): then `A + B` is full over its image except possibly at one end.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited.Trio

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {N : ℕ} [NeZero N]

/-- The part of `X` over `u`. -/
def fib (φ : G →+ ZMod N) (X : Finset G) (u : ZMod N) : Finset G := X.filter (fun x => φ x = u)

/-- `S` contains the whole fibre over `u`. -/
def Full (φ : G →+ ZMod N) (S : Finset G) (u : ZMod N) : Prop := ∀ x, φ x = u → x ∈ S

/-- Order of the kernel. -/
noncomputable def kc (φ : G →+ ZMod N) : ℕ := (fs φ.ker).card

theorem kc_pos (φ : G →+ ZMod N) : 0 < kc φ := fs_pos _

variable {φ : G →+ ZMod N}

theorem mem_fib {X : Finset G} {u : ZMod N} {x : G} : x ∈ fib φ X u ↔ x ∈ X ∧ φ x = u := by
  simp [fib]

theorem fib_ne {X : Finset G} {u : ZMod N} (h : u ∈ X.image φ) : (fib φ X u).Nonempty := by
  obtain ⟨x, hx, rfl⟩ := mem_image.1 h; exact ⟨x, mem_fib.2 ⟨hx, rfl⟩⟩

theorem card_full (hφ : Function.Surjective φ) (u : ZMod N) : (fib φ univ u).card = kc φ := by
  obtain ⟨g, rfl⟩ := hφ u
  have : fib φ univ (φ g) = g +ᵥ fs φ.ker := by
    ext x
    rw [mem_fib, mem_vadd_finset]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨x - g, mem_fs.2 (by rw [AddMonoidHom.mem_ker, map_sub, h, sub_self]), by simp⟩
    · rintro ⟨y, hy, rfl⟩
      have := mem_fs.1 hy
      rw [AddMonoidHom.mem_ker] at this
      simp [this]
  rw [this, card_vadd_finset, kc]

theorem fib_le (hφ : Function.Surjective φ) (X : Finset G) (u : ZMod N) :
    (fib φ X u).card ≤ kc φ := by
  rw [← card_full hφ u]
  exact card_le_card (filter_subset_filter _ (subset_univ _))

theorem mem_add_ker {X : Finset G} {x : G} : x ∈ X + fs φ.ker ↔ φ x ∈ X.image φ := by
  rw [mem_add_fs, mem_image]
  refine exists_congr fun y => and_congr_right fun _ => ?_
  rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero, eq_comm]

/-- Lower bound: full fibres over `F` plus a set off `F`. -/
theorem card_ge (hφ : Function.Surjective φ) {S T : Finset G} {F : Finset (ZMod N)}
    (hF : ∀ u ∈ F, Full φ S u) (hT : T ⊆ S) (hTF : ∀ t ∈ T, φ t ∉ F) :
    F.card * kc φ + T.card ≤ S.card := by
  have h1 : (F.biUnion (fun u => fib φ univ u)).card = F.card * kc φ := by
    rw [card_biUnion, sum_congr rfl (fun u _ => card_full hφ u), sum_const, smul_eq_mul]
    intro u _ v _ huv
    rw [Function.onFun, disjoint_left]; intro x hx hx'
    exact huv ((mem_fib.1 hx).2.symm.trans (mem_fib.1 hx').2)
  rw [← h1, ← card_union_of_disjoint]
  · apply card_le_card
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨u, hu, hx⟩ := mem_biUnion.1 hx
      exact hF u hu x (mem_fib.1 hx).2
    · exact hT hx
  · rw [disjoint_left]; intro x hx hx'
    obtain ⟨u, hu, hx⟩ := mem_biUnion.1 hx
    apply hTF x hx'; rw [(mem_fib.1 hx).2]; exact hu

/-- Upper bound: `|X| ≤ |X over W| + |image off W| · |ker φ|`. -/
theorem card_le_off (hφ : Function.Surjective φ) {X : Finset G} {F : Finset (ZMod N)}
    (hF : X.image φ ⊆ F) (W : Finset (ZMod N)) :
    X.card ≤ ∑ u ∈ W, (fib φ X u).card + (F \ W).card * kc φ := by
  have h1 : X ⊆ W.biUnion (fun u => fib φ X u) ∪ (F \ W).biUnion (fun u => fib φ X u) := by
    intro x hx
    by_cases h : φ x ∈ W
    · exact mem_union_left _ (mem_biUnion.2 ⟨φ x, h, mem_fib.2 ⟨hx, rfl⟩⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨φ x, mem_sdiff.2 ⟨hF (mem_image_of_mem _ hx), h⟩,
        mem_fib.2 ⟨hx, rfl⟩⟩)
  refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le ?_))
  refine card_biUnion_le.trans ?_
  rw [← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun u _ => fib_le hφ X u

theorem card_sat (hφ : Function.Surjective φ) (X : Finset G) :
    (X + fs φ.ker).card = (X.image φ).card * kc φ := by
  apply le_antisymm
  · have := card_le_off (X := X + fs φ.ker) (F := X.image φ) hφ (by
      intro u hu; obtain ⟨x, hx, rfl⟩ := mem_image.1 hu; exact mem_add_ker.1 hx) ∅
    simpa using this
  · have := card_ge (S := X + fs φ.ker) (T := ∅) (F := X.image φ) hφ (by
      intro u hu x hx; rw [mem_add_ker, hx]; exact hu) (empty_subset _) (by simp)
    simpa using this

theorem card_le_img (hφ : Function.Surjective φ) (X : Finset G) :
    X.card ≤ (X.image φ).card * kc φ := by
  rw [← card_sat hφ]; exact card_le_card (subset_add_fs _ _)

theorem card_G (hφ : Function.Surjective φ) : Fintype.card G = N * kc φ := by
  have h1 := card_le_img hφ (univ : Finset G)
  have h2 := card_ge (S := (univ : Finset G)) (T := ∅) (F := univ) hφ
    (fun u _ x _ => mem_univ x) (empty_subset _) (by simp)
  rw [image_univ_of_surjective hφ, card_univ, card_univ, ZMod.card] at h1
  rw [card_univ, card_univ, ZMod.card] at h2
  simp only [card_empty, add_zero] at h2
  exact le_antisymm h1 h2

/-- If `x ∉ A + B` over `u + v`, then `|A_u| + |B_v| ≤ |ker φ|`. -/
theorem pair_le (hφ : Function.Surjective φ) {A B : Finset G} {u v : ZMod N} {x : G}
    (hx : x ∉ A + B) (hxu : φ x = u + v) : (fib φ A u).card + (fib φ B v).card ≤ kc φ := by
  have hinj : (fib φ B v).card = ((fib φ B v).image (fun b => x - b)).card :=
    (card_image_of_injective _ (fun a b h => by simpa using h)).symm
  rw [hinj, ← card_union_of_disjoint, ← card_full hφ u]
  · apply card_le_card
    intro y hy
    rcases mem_union.1 hy with hy | hy
    · exact mem_fib.2 ⟨mem_univ _, (mem_fib.1 hy).2⟩
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
      exact mem_fib.2 ⟨mem_univ _, by rw [map_sub, hxu, (mem_fib.1 hb).2]; abel⟩
  · rw [disjoint_left]; intro y hy hy'
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hy'
    apply hx
    exact mem_add.2 ⟨x - b, (mem_fib.1 hy).1, b, (mem_fib.1 hb).1, by abel⟩

/-- `A` is a nontrivial proper near sequence, relative to `ker φ`, with image `I x a`. -/
def Near (φ : G →+ ZMod N) (A : Finset G) (x : ZMod N) (a : ℕ) : Prop :=
  A.image φ = I x a ∧ 2 ≤ a ∧ a + 2 ≤ N ∧ (a - 1) * kc φ < A.card

theorem Near.crit (hφ : Function.Surjective φ) {A : Finset G} {x : ZMod N} {a : ℕ}
    (h : Near φ A x a) : (A + fs φ.ker).card < A.card + (fs φ.ker).card := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [card_sat hφ, h1, card_I (by omega)]
  change a * kc φ < A.card + kc φ
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  rw [add_mul]; simp only [Nat.add_sub_cancel] at h4; omega

theorem Near.nonempty {A : Finset G} {x : ZMod N} {a : ℕ} (h : Near φ A x a) : A.Nonempty :=
  card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) h.2.2.2)

theorem image_add_hom (A B : Finset G) : (A + B).image φ = A.image φ + B.image φ := image_add φ

/-- BDM Lemma 7.3, Claim 1. -/
theorem cov (hφ : Function.Surjective φ) {A B : Finset G} {x : ZMod N} {a : ℕ}
    (hA : Near φ A x a) (hB : B.Nonempty) (hcr : (A + B).card < A.card + B.card)
    (hne : A.image φ + B.image φ ≠ univ) :
    ∃ y, B.image φ = I y (B.image φ).card ∧ a + (B.image φ).card ≤ N := by
  have hp := purify_all (B := B) hA.nonempty (hA.crit hφ)
  rw [← add_assoc, card_sat hφ, card_sat hφ, image_add_hom] at hp
  have hAc := card_le_img hφ A
  rw [hA.1, card_I (by have := hA.2.2.1; omega)] at hAc
  have hlt : (A.image φ + B.image φ).card * kc φ < (a + (B.image φ).card) * kc φ := by
    rw [add_mul]; omega
  have hlt := lt_of_mul_lt_mul_right hlt (Nat.zero_le _)
  rw [hA.1] at hlt hne
  exact eq_I_of_crit (hB.image _) hA.2.1 hlt hne

theorem ne_idx {x : ZMod N} {i j : ℕ} (hi : i < N) (hj : j < N) (hij : i ≠ j) :
    x + (i : ZMod N) ≠ x + j := fun h => hij (natCast_inj_lt hi hj (add_left_cancel h))

theorem notMem_I_shift {x : ZMod N} {p k L : ℕ} (hk : k + L ≤ N) (hp : p < N)
    (h : p < k ∨ k + L ≤ p) : x + (p : ZMod N) ∉ I (x + (k : ZMod N)) L := by
  intro hc
  obtain ⟨i, hi, e⟩ := mem_I.1 hc
  have : x + ((k + i : ℕ) : ZMod N) = x + p := by push_cast; rw [← e]; ring
  exact ne_idx (by omega) hp (by omega) this

theorem fib_add_le {A B : Finset G} {u v w : ZMod N} (hv : v ∈ B.image φ) (hw : w = u + v) :
    (fib φ A u).card ≤ (fib φ (A + B) w).card := by
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hv
  rw [← card_vadd_finset b]
  apply card_le_card
  intro z hz
  obtain ⟨y, hy, rfl⟩ := mem_vadd_finset.1 hz
  obtain ⟨hy1, hy2⟩ := mem_fib.1 hy
  refine mem_fib.2 ⟨mem_add.2 ⟨y, hy1, b, hb, by simp [add_comm]⟩, ?_⟩
  rw [vadd_eq_add, map_add, hy2, hw, add_comm]

theorem fib_card_two (hφ : Function.Surjective φ) {A : Finset G} {x : ZMod N} {a i j : ℕ}
    (hA : A.image φ = I x a) (haN : a ≤ N) (hi : i < a) (hj : j < a) (hij : i ≠ j) :
    A.card ≤ (fib φ A (x + i)).card + (fib φ A (x + j)).card + (a - 2) * kc φ := by
  have hne := ne_idx (x := x) (by omega) (by omega) hij (N := N)
  have h := card_le_off hφ hA.subset {x + (i : ZMod N), x + (j : ZMod N)}
  rw [sum_pair hne, card_sdiff_of_subset, card_pair hne, card_I haN] at h
  · exact h
  · intro u hu
    rcases mem_insert.1 hu with rfl | hu
    · exact mem_I.2 ⟨i, hi, rfl⟩
    · rw [mem_singleton] at hu; subst hu; exact mem_I.2 ⟨j, hj, rfl⟩

/-- `A + (B ∪ coset)` in the two-coset case. -/
theorem two_step (hφ : Function.Surjective φ) {A B : Finset G} {x : ZMod N} {a : ℕ}
    (hA : Near φ A x a) (hcr : (A + B).card < A.card + B.card) {v v' u : ZMod N}
    (hv : v ∈ B.image φ) (hv' : v' ∈ B.image φ) (hB : B.image φ ⊆ {v, v'}) (hvv : v ≠ v')
    (hu : u + v' ∉ I (x + v) a) :
    (fib φ A u).card + (a - 1) * kc φ < A.card + (fib φ B v').card := by
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hv
  have hp := purify hA.nonempty (hA.crit hφ) hb
  set R := b +ᵥ fs φ.ker with hR
  have hRm : ∀ z, z ∈ R ↔ φ z = φ b := by
    intro z; rw [hR, mem_vadd_finset]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have := mem_fs.1 hy
      rw [AddMonoidHom.mem_ker] at this
      simp [this]
    · intro h
      exact ⟨z - b, mem_fs.2 (by rw [AddMonoidHom.mem_ker, map_sub, h, sub_self]), by simp⟩
  have h1 : (I (x + φ b) a).card * kc φ + (fib φ (A + B) (u + v')).card ≤ (A + (B ∪ R)).card := by
    apply card_ge hφ
    · intro w hw z hz
      obtain ⟨i, hi, rfl⟩ := mem_I.1 hw
      have : x + (i : ZMod N) ∈ A.image φ := by rw [hA.1]; exact mem_I.2 ⟨i, hi, rfl⟩
      obtain ⟨y, hy, hyi⟩ := mem_image.1 this
      refine mem_add.2 ⟨y, hy, z - y, mem_union_right _ ((hRm _).2 ?_), by abel⟩
      rw [map_sub, hz, hyi]; ring
    · exact (filter_subset _ _).trans (add_subset_add_left subset_union_left)
    · intro t ht; rw [(mem_fib.1 ht).2]; exact hu
  rw [card_I (by have := hA.2.2.1; omega)] at h1
  have h2 := fib_add_le (A := A) (u := u) hv' rfl
  have h3 : (B ∪ R).card ≤ (fib φ B v').card + kc φ := by
    have : B ∪ R ⊆ fib φ B v' ∪ R := by
      intro z hz
      rcases mem_union.1 hz with hz | hz
      · have := hB (mem_image_of_mem φ hz)
        rcases mem_insert.1 this with h | h
        · exact mem_union_right _ ((hRm z).2 h)
        · exact mem_union_left _ (mem_fib.2 ⟨hz, mem_singleton.1 h⟩)
      · exact mem_union_right _ hz
    refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
    rw [hR, card_vadd_finset]; rfl
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by have := hA.2.1; omega⟩
  rw [add_mul] at h1
  simp only [Nat.add_sub_cancel]
  omega

theorem middle_two (hφ : Function.Surjective φ) {A B : Finset G} {x y : ZMod N} {a : ℕ}
    (hA : Near φ A x a) (hB : B.image φ = I y 2) (hcr : (A + B).card < A.card + B.card)
    {p : ℕ} (hp1 : 1 ≤ p) (hp : p + 1 ≤ a) : Full φ (A + B) (x + y + p) := by
  intro z hz
  by_contra hcon
  obtain ⟨hA1, ha2, haN, hAc⟩ := hA
  have hA : Near φ A x a := ⟨hA1, ha2, haN, hAc⟩
  have hv0 : y + ((0 : ℕ) : ZMod N) ∈ B.image φ := by rw [hB]; exact mem_I.2 ⟨0, by omega, rfl⟩
  have hv1 : y + ((1 : ℕ) : ZMod N) ∈ B.image φ := by rw [hB]; exact mem_I.2 ⟨1, by omega, rfl⟩
  have hBs : B.image φ ⊆ {y + ((0 : ℕ) : ZMod N), y + ((1 : ℕ) : ZMod N)} := by
    rw [hB]; intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_I.1 hu
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp
  have hne01 := ne_idx (x := y) (i := 0) (j := 1) (by omega) (by omega) (by omega) (N := N)
  have e1 := two_step hφ hA hcr (u := x + (0 : ℕ)) hv1 hv0 (by rw [pair_comm]; exact hBs) hne01.symm (by
    have := notMem_I_shift (x := x + y) (p := 0) (k := 1) (L := a) (by omega) (by omega) (by omega)
    rwa [show x + (0 : ℕ) + (y + (0 : ℕ)) = x + y + (0 : ℕ) by push_cast; ring,
      show x + (y + (1 : ℕ)) = x + y + (1 : ℕ) by ring])
  have e2 := two_step hφ hA hcr (u := x + (a - 1 : ℕ)) hv0 hv1 hBs hne01 (by
    have := notMem_I_shift (x := x + y) (p := a) (k := 0) (L := a) (by omega) (by omega) (by omega)
    rwa [show x + (a - 1 : ℕ) + (y + (1 : ℕ)) = x + y + (a : ℕ) by
        rw [Nat.cast_sub (by omega)]; ring,
      show x + (y + (0 : ℕ)) = x + y + (0 : ℕ) by ring])
  have e3 := pair_le hφ (u := x + p) (v := y + (0 : ℕ)) hcon (by rw [hz]; push_cast; ring)
  have e4 := pair_le hφ (u := x + (p - 1 : ℕ)) (v := y + (1 : ℕ)) hcon (by
    rw [hz, Nat.cast_sub hp1]; ring)
  have e5 := fib_card_two hφ hA1 (by omega) (i := p) (j := p - 1) (by omega) (by omega) (by omega)
  have e6 := fib_card_two hφ hA1 (by omega) (i := 0) (j := a - 1) (by omega) (by omega) (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 2 := ⟨a - 2, by omega⟩
  simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega, add_mul, one_mul] at *
  omega

/-- Removing one end coset of `B` keeps the pair critical. -/
theorem drop_crit {A B : Finset G} {u v : ZMod N} (hu : u ∈ A.image φ)
    (hcr : (A + B).card < A.card + B.card)
    (hoff : ∀ u' ∈ A.image φ, ∀ v' ∈ B.image φ, v' ≠ v → u' + v' ≠ u + v) :
    (A + B.filter (fun b => φ b ≠ v)).card < A.card + (B.filter (fun b => φ b ≠ v)).card := by
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hu
  have h1 : (a +ᵥ fib φ B v) ∪ (A + B.filter (fun b => φ b ≠ v)) ⊆ A + B := by
    apply union_subset
    · intro z hz
      obtain ⟨b, hb, rfl⟩ := mem_vadd_finset.1 hz
      exact add_mem_add ha (mem_fib.1 hb).1
    · exact add_subset_add_left (filter_subset _ _)
  have h2 : Disjoint (a +ᵥ fib φ B v) (A + B.filter (fun b => φ b ≠ v)) := by
    rw [disjoint_left]; intro z hz hz'
    obtain ⟨b, hb, rfl⟩ := mem_vadd_finset.1 hz
    obtain ⟨a', ha', b', hb', e⟩ := mem_add.1 hz'
    obtain ⟨hb1, hb2⟩ := mem_filter.1 hb'
    apply hoff _ (mem_image_of_mem _ ha') _ (mem_image_of_mem _ hb1) hb2
    rw [← (mem_fib.1 hb).2, ← map_add, ← map_add, e]; rfl
  have h3 := card_le_card h1
  rw [card_union_of_disjoint h2, card_vadd_finset] at h3
  have h4 : (fib φ B v).card + (B.filter (fun b => φ b ≠ v)).card = B.card :=
    card_filter_add_card_filter_not _
  omega

/-- BDM Lemma 7.3, the inner cosets. -/
theorem middle (hφ : Function.Surjective φ) {A : Finset G} {x : ZMod N} {a : ℕ}
    (hA : Near φ A x a) (b : ℕ) : ∀ (B : Finset G) (y : ZMod N), B.image φ = I y (b + 2) →
    a + (b + 2) ≤ N → (A + B).card < A.card + B.card →
    ∀ p : ℕ, 1 ≤ p → p + 1 ≤ a + b → Full φ (A + B) (x + y + p) := by
  have ha2 := hA.2.1
  induction b with
  | zero => intro B y hB _ hcr p hp1 hp; exact middle_two hφ hA hB hcr hp1 hp
  | succ b ih =>
    intro B y hB hN hcr p hp1 hp
    have hmemA : ∀ i < a, x + (i : ZMod N) ∈ A.image φ := fun i hi => by
      rw [hA.1]; exact mem_I.2 ⟨i, hi, rfl⟩
    by_cases h1 : p + 1 ≤ a + b
    · have hc := drop_crit (v := y + ((b + 2 : ℕ) : ZMod N)) (hmemA (a - 1) (by omega)) hcr (by
        intro u hu v hv hne e
        rw [hA.1] at hu; rw [hB] at hv
        obtain ⟨i, hi, rfl⟩ := mem_I.1 hu
        obtain ⟨j, hj, rfl⟩ := mem_I.1 hv
        have hjb : j ≠ b + 2 := fun h => hne (by rw [h])
        refine ne_idx (x := x + y) (i := i + j) (j := a - 1 + (b + 2)) (N := N) (by omega) (by omega)
          (by omega) ?_
        push_cast at e ⊢; linear_combination e)
      have himg : (B.filter (fun b' => φ b' ≠ y + ((b + 2 : ℕ) : ZMod N))).image φ = I y (b + 2) := by
        ext u
        rw [mem_I]
        constructor
        · intro hu
          obtain ⟨z, hz, rfl⟩ := mem_image.1 hu
          obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
          have := mem_image_of_mem φ hz1
          rw [hB] at this
          obtain ⟨j, hj, e⟩ := mem_I.1 this
          exact ⟨j, by
            have : j ≠ b + 2 := fun h => hz2 (by rw [← e, h])
            omega, e⟩
        · rintro ⟨j, hj, rfl⟩
          have : y + (j : ZMod N) ∈ B.image φ := by rw [hB]; exact mem_I.2 ⟨j, by omega, rfl⟩
          obtain ⟨z, hz, e⟩ := mem_image.1 this
          exact mem_image.2 ⟨z, mem_filter.2 ⟨hz, by
            rw [e]; exact ne_idx (by omega) (by omega) (by omega)⟩, e⟩
      have := ih _ y himg (by omega) hc p hp1 h1
      exact fun z hz => add_subset_add_left (filter_subset _ _) (this z hz)
    · have hc := drop_crit (v := y + ((0 : ℕ) : ZMod N)) (hmemA 0 (by omega)) hcr (by
        intro u hu v hv hne e
        rw [hA.1] at hu; rw [hB] at hv
        obtain ⟨i, hi, rfl⟩ := mem_I.1 hu
        obtain ⟨j, hj, rfl⟩ := mem_I.1 hv
        have hjb : j ≠ 0 := fun h => hne (by rw [h])
        refine ne_idx (x := x + y) (i := i + j) (j := 0) (N := N) (by omega) (by omega)
          (by omega) ?_
        push_cast at e ⊢; linear_combination e)
      have himg : (B.filter (fun b' => φ b' ≠ y + ((0 : ℕ) : ZMod N))).image φ = I (y + 1) (b + 2) := by
        ext u
        rw [mem_I]
        constructor
        · intro hu
          obtain ⟨z, hz, rfl⟩ := mem_image.1 hu
          obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
          have := mem_image_of_mem φ hz1
          rw [hB] at this
          obtain ⟨j, hj, e⟩ := mem_I.1 this
          have : j ≠ 0 := fun h => hz2 (by rw [← e, h])
          exact ⟨j - 1, by omega, by rw [← e, Nat.cast_sub (by omega)]; push_cast; ring⟩
        · rintro ⟨j, hj, rfl⟩
          have : y + ((j + 1 : ℕ) : ZMod N) ∈ B.image φ := by
            rw [hB]; exact mem_I.2 ⟨j + 1, by omega, rfl⟩
          obtain ⟨z, hz, e⟩ := mem_image.1 this
          exact mem_image.2 ⟨z, mem_filter.2 ⟨hz, by
            rw [e]; exact ne_idx (by omega) (by omega) (by omega)⟩, by rw [e]; push_cast; ring⟩
      have := ih _ (y + 1) himg (by omega) hc (p - 1) (by omega) (by omega)
      intro z hz
      refine add_subset_add_left (filter_subset _ _) (this z ?_)
      rw [hz, Nat.cast_sub hp1]; push_cast; ring

/-- A sum of two parts of fibres that does not fill the fibre: Kneser's bound with stabilizer of
index at least two. -/
theorem end_bound (hφ : Function.Surjective φ) {P Q : Finset G} {u v : ZMod N} (hP : P.Nonempty)
    (hQ : Q.Nonempty) (hPu : ∀ x ∈ P, φ x = u) (hQv : ∀ x ∈ Q, φ x = v) {z : G}
    (hz : φ z = u + v) (hzn : z ∉ P + Q) : 2 * (P.card + Q.card) ≤ 2 * (P + Q).card + kc φ := by
  have hS : (P + Q).Nonempty := hP.add hQ
  set K := (P + Q).addStabSubgroup hS
  have hSu : ∀ s ∈ P + Q, φ s = u + v := by
    intro s hs; obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs
    rw [map_add, hPu a ha, hQv b hb]
  have hK : fs K = (P + Q).addStab := by ext x; rw [mem_fs, mem_addStabSubgroup]
  obtain ⟨s, hs⟩ := hS
  have hstab : ∀ g ∈ K, g + s ∈ P + Q := fun g hg =>
    (mem_addStab' ⟨s, hs⟩).1 ((mem_addStabSubgroup ⟨s, hs⟩).1 hg) s hs
  have hKH : K ≤ φ.ker := by
    intro g hg
    have := hSu _ (hstab g hg)
    rw [map_add, hSu s hs] at this
    rw [AddMonoidHom.mem_ker]; simpa using this
  obtain ⟨r, hr⟩ := fs_dvd_fs hKH
  have hr2 : 2 ≤ r := by
    by_contra hcon
    have h1 : fs K = fs φ.ker := by
      apply eq_of_subset_of_card_le
      · intro x hx; exact mem_fs.2 (hKH (mem_fs.1 hx))
      · rw [hr]
        calc (fs K).card * r ≤ (fs K).card * 1 := Nat.mul_le_mul_left _ (by omega)
          _ = _ := mul_one _
    apply hzn
    have : z - s ∈ K := by
      rw [← mem_fs, h1, mem_fs, AddMonoidHom.mem_ker, map_sub, hz, hSu s hs, sub_self]
    have := hstab _ this
    simpa using this
  have h1 := add_kneser P Q
  have h2 := card_le_card (subset_add_addStab (X := P) ⟨s, hs⟩)
  have h3 := card_le_card (subset_add_addStab (X := Q) ⟨s, hs⟩)
  rw [hK] at hr
  have : 2 * (P + Q).addStab.card ≤ kc φ := by
    rw [kc, hr, mul_comm]; exact Nat.mul_le_mul_left _ hr2
  omega

/-- **BDM Lemma 7.3**: `A + B` is full over its image except possibly at one end. -/
theorem full73 (hφ : Function.Surjective φ) {A B : Finset G} {x y : ZMod N} {a b : ℕ}
    (hA : Near φ A x a) (hb : 2 ≤ b) (hB : B.image φ = I y b) (hN : a + b ≤ N)
    (hcr : (A + B).card < A.card + B.card) :
    (∀ p : ℕ, 1 ≤ p → p + 3 ≤ a + b → Full φ (A + B) (x + y + p)) ∧
      (Full φ (A + B) (x + y + (0 : ℕ)) ∨ Full φ (A + B) (x + y + (a + b - 2 : ℕ))) := by
  have ha2 := hA.2.1
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
  have hmid := middle hφ hA k B y hB hN hcr
  refine ⟨fun p h1 h2 => hmid p h1 (by omega), ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, h1⟩ := hcon
  unfold Full at h0 h1
  push Not at h0 h1
  obtain ⟨z0, hz0, hn0⟩ := h0
  obtain ⟨z1, hz1, hn1⟩ := h1
  have mA : ∀ i < a, x + (i : ZMod N) ∈ A.image φ := fun i hi => by
    rw [hA.1]; exact mem_I.2 ⟨i, hi, rfl⟩
  have mB : ∀ i < k + 2, y + (i : ZMod N) ∈ B.image φ := fun i hi => by
    rw [hB]; exact mem_I.2 ⟨i, hi, rfl⟩
  have hsub : ∀ u v, fib φ A u + fib φ B v ⊆ A + B := fun u v =>
    add_subset_add (filter_subset _ _) (filter_subset _ _)
  have b0 := end_bound hφ (fib_ne (mA 0 (by omega))) (fib_ne (mB 0 (by omega)))
    (fun x hx => (mem_fib.1 hx).2) (fun x hx => (mem_fib.1 hx).2) (z := z0)
    (by rw [hz0]; push_cast; ring) (fun h => hn0 (hsub _ _ h))
  have b1 := end_bound hφ (fib_ne (mA (a - 1) (by omega))) (fib_ne (mB (k + 1) (by omega)))
    (fun x hx => (mem_fib.1 hx).2) (fun x hx => (mem_fib.1 hx).2) (z := z1)
    (by rw [hz1, show a + (k + 2) - 2 = (a - 1) + (k + 1) by omega]; push_cast; ring)
    (fun h => hn1 (hsub _ _ h))
  have c1 := fib_card_two hφ hA.1 (by omega) (i := 0) (j := a - 1) (by omega) (by omega) (by omega)
  have c2 := fib_card_two hφ hB (by omega) (i := 0) (j := k + 1) (by omega) (by omega) (by omega)
  set S0 := fib φ A (x + (0 : ℕ)) + fib φ B (y + (0 : ℕ))
  set S1 := fib φ A (x + (a - 1 : ℕ)) + fib φ B (y + (k + 1 : ℕ))
  have hS0 : ∀ s ∈ S0, φ s = x + y + (0 : ℕ) := by
    intro s hs; obtain ⟨p, hp, q, hq, rfl⟩ := mem_add.1 hs
    rw [map_add, (mem_fib.1 hp).2, (mem_fib.1 hq).2]; push_cast; ring
  have hS1 : ∀ s ∈ S1, φ s = x + y + (a - 1 + (k + 1) : ℕ) := by
    intro s hs; obtain ⟨p, hp, q, hq, rfl⟩ := mem_add.1 hs
    rw [map_add, (mem_fib.1 hp).2, (mem_fib.1 hq).2]; push_cast; ring
  have hge := card_ge (S := A + B) (T := S0 ∪ S1) (F := I (x + y + (1 : ℕ)) (a + k - 1)) hφ (by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := mem_I.1 hu
      have := hmid (i + 1) (by omega) (by omega)
      rwa [show x + y + ((i + 1 : ℕ) : ZMod N) = x + y + (1 : ℕ) + i by push_cast; ring] at this)
    (union_subset (hsub _ _) (hsub _ _)) (by
      intro t ht
      rcases mem_union.1 ht with ht | ht
      · rw [hS0 t ht]; exact notMem_I_shift (by omega) (by omega) (by omega)
      · rw [hS1 t ht]; exact notMem_I_shift (by omega) (by omega) (by omega))
  rw [card_I (by omega), card_union_of_disjoint (by
    rw [disjoint_left]; intro s hs hs'
    exact ne_idx (x := x + y) (N := N) (i := 0) (j := a - 1 + (k + 1)) (by omega) (by omega) (by omega)
      ((hS0 s hs).symm.trans (hS1 s hs')))] at hge
  obtain ⟨l, rfl⟩ : ∃ l, a = l + 2 := ⟨a - 2, by omega⟩
  rw [show l + 2 + k - 1 = l + k + 1 by omega, add_mul, add_mul] at hge
  simp only [Nat.add_sub_cancel] at c1 c2
  omega

end BridgePlan.Cited.Trio
