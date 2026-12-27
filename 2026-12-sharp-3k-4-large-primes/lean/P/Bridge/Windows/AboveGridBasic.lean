import P.Bridge.Windows.AboveCfg
import P.Bridge.Windows.Symm

/-!
# Above four: counting in multiplier coordinates (finite part)

For a multiplier `m n ∈ ℤ/p_n` the *phase* of a residue `a` is `ph m n a = (m a mod p)/p ∈ [0,1)`.
`cnt m n Y t = ∑_{a ∈ Y} ⌈t - ph a⌉`: for `t₁ ≤ t₂`, `cnt Y t₂ - cnt Y t₁` is the number of pairs
`(a, j)`, `a ∈ Y`, `j ∈ ℤ`, with `t₁ ≤ ph a + j < t₂` (each `a` counted once per lift). It satisfies
`cnt Y (t+1) = cnt Y t + |Y|`, and for the whole group `cnt univ t = ⌈t p⌉` (Hermite's identity,
`cnt_univ`), which is the *grid bound*.

Also: limits along the fixed ultrafilter `ulim`, and the saturation `|A + B| + |C| = p` of an extremal
failure (`sat_card`), and `solved_of_lt` (an admissible trio of smaller excess is solved).
-/

open Finset Filter Topology
open scoped Pointwise

namespace BridgePlan.Above

open LowDensity

/-! ### Hermite's identity -/

lemma ceil_sub_div_eq {p : ℕ} (hp : 0 < p) (t : ℝ) (v : ℕ) :
    ⌈t - (v : ℝ) / p⌉ = ⌈((⌈t * p⌉ : ℤ) - (v : ℝ)) / p⌉ := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  apply le_antisymm
  · apply Int.ceil_le.2
    have h1 : ((⌈t * p⌉ : ℤ) - (v : ℝ)) / p ≤ ⌈((⌈t * p⌉ : ℤ) - (v : ℝ)) / p⌉ := Int.le_ceil _
    have h2 : t * p ≤ (⌈t * p⌉ : ℝ) := Int.le_ceil _
    have : t - (v : ℝ) / p ≤ ((⌈t * p⌉ : ℤ) - (v : ℝ)) / p := by
      rw [le_div_iff₀ hp', sub_mul, div_mul_cancel₀ _ hp'.ne']; linarith
    linarith
  · apply Int.ceil_le.2
    set k := ⌈t - (v : ℝ) / p⌉
    have hk : t - (v : ℝ) / p ≤ k := Int.le_ceil _
    have h3 : t * p ≤ (k * p + v : ℤ) := by
      push_cast
      have := mul_le_mul_of_nonneg_right hk hp'.le
      rw [sub_mul, div_mul_cancel₀ _ hp'.ne'] at this; linarith
    have h4 : ⌈t * p⌉ ≤ k * p + v := Int.ceil_le.2 h3
    have h4' : ((⌈t * p⌉ : ℤ) : ℝ) ≤ (k : ℝ) * p + v := by exact_mod_cast h4
    rw [div_le_iff₀ hp']; linarith

lemma sum_ceil_int {p : ℕ} (hp : 0 < p) (M : ℤ) :
    ∑ v ∈ range p, ⌈((M : ℝ) - (v : ℝ)) / p⌉ = M := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  set q := M / p
  set r := M % p
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hpz.ne'
  have hrp : r < p := Int.emod_lt_of_pos _ hpz
  have hM : M = q * p + r := by have := Int.emod_add_ediv_mul M p; linarith
  have hterm : ∀ v ∈ range p, ⌈((M : ℝ) - (v : ℝ)) / p⌉ = q + if (v : ℤ) < r then 1 else 0 := by
    intro v hv
    have hvp : (v : ℝ) < p := by exact_mod_cast mem_range.1 hv
    have e : ((M : ℝ) - v) / p = q + ((r : ℝ) - v) / p := by
      rw [hM]; push_cast; field_simp; ring
    rw [e, add_comm, Int.ceil_add_intCast, add_comm]
    congr 1
    split_ifs with h
    · rw [Int.ceil_eq_iff]
      have hr' : (v : ℝ) < r := by exact_mod_cast h
      constructor
      · push_cast; simp only [sub_self]; exact div_pos (by linarith) hp'
      · push_cast; rw [div_le_iff₀ hp']; have : (r : ℝ) < p := by exact_mod_cast hrp
        linarith
    · rw [Int.ceil_eq_iff]
      have hr' : (r : ℝ) ≤ v := by exact_mod_cast not_lt.1 h
      constructor
      · push_cast; rw [lt_div_iff₀ hp']; have : (0 : ℝ) ≤ r := by exact_mod_cast hr0
        linarith
      · push_cast; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hp'.le
  rw [sum_congr rfl hterm, sum_add_distrib, sum_const, card_range, sum_ite, sum_const_zero,
    add_zero, sum_const]
  have hcard : ((range p).filter (fun v : ℕ => (v : ℤ) < r)).card = r.toNat := by
    have : (range p).filter (fun v : ℕ => (v : ℤ) < r) = range r.toNat := by
      ext v; simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨-, h⟩; omega
      · intro h; constructor <;> omega
    rw [this, card_range]
  rw [hcard, hM]
  simp only [nsmul_eq_mul, smul_eq_mul, mul_one]
  rw [Int.toNat_of_nonneg hr0]; ring

theorem sum_ceil_range {p : ℕ} (hp : 0 < p) (t : ℝ) :
    ∑ v ∈ range p, ⌈t - (v : ℝ) / p⌉ = ⌈t * p⌉ := by
  rw [sum_congr rfl fun v _ => ceil_sub_div_eq hp t v]
  exact sum_ceil_int hp _

/-! ### Phases and counts -/

variable {F : FailSeq}

/-- Phase `(m a mod p)/p ∈ [0,1)`. -/
noncomputable def ph (m : (n : ℕ) → ZMod (F.p n)) (n : ℕ) (a : ZMod (F.p n)) : ℝ :=
  ((m n * a).val : ℝ) / F.p n

/-- `cnt m n Y t = ∑_{a ∈ Y} ⌈t - ph a⌉`. -/
noncomputable def cnt (m : (n : ℕ) → ZMod (F.p n)) (n : ℕ) (Y : Finset (ZMod (F.p n))) (t : ℝ) : ℤ :=
  ∑ a ∈ Y, ⌈t - ph m n a⌉

variable (m : (n : ℕ) → ZMod (F.p n))

lemma p_pos (n : ℕ) : 0 < F.p n := (F.fact n).out.pos

lemma p_pos' (n : ℕ) : (0 : ℝ) < F.p n := by exact_mod_cast p_pos n

lemma ph_nonneg (n : ℕ) (a : ZMod (F.p n)) : 0 ≤ ph m n a := div_nonneg (Nat.cast_nonneg _) (p_pos' n).le

lemma ph_lt_one (n : ℕ) (a : ZMod (F.p n)) : ph m n a < 1 := by
  haveI : NeZero (F.p n) := ⟨(p_pos n).ne'⟩
  rw [ph, div_lt_one (p_pos' n)]; exact_mod_cast ZMod.val_lt _

lemma ph_add (n : ℕ) (a b : ZMod (F.p n)) : ∃ k : ℤ, ph m n (a + b) = ph m n a + ph m n b + k := by
  haveI : NeZero (F.p n) := ⟨(p_pos n).ne'⟩
  refine ⟨-(((m n * a).val + (m n * b).val) / F.p n : ℕ), ?_⟩
  rw [ph, ph, ph, mul_add, ZMod.val_add]
  have hp := p_pos' (F := F) n
  have := Nat.mod_add_div ((m n * a).val + (m n * b).val) (F.p n)
  have e : ((((m n * a).val + (m n * b).val) % F.p n : ℕ) : ℝ) +
      (F.p n : ℝ) * (((m n * a).val + (m n * b).val) / F.p n : ℕ) =
      ((m n * a).val : ℝ) + (m n * b).val := by exact_mod_cast this
  have hp0 : (F.p n : ℝ) ≠ 0 := hp.ne'
  rw [Int.cast_neg, Int.cast_natCast]
  field_simp
  linarith

lemma ph_sub (n : ℕ) (z b : ZMod (F.p n)) : ∃ k : ℤ, ph m n (z - b) = ph m n z - ph m n b + k := by
  obtain ⟨k, hk⟩ := ph_add m n (z - b) b
  refine ⟨-k, ?_⟩
  rw [sub_add_cancel] at hk; push_cast; linarith

/-- Window count of one residue: the number of `j` with `t₁ ≤ ph y + j < t₂`. -/
noncomputable def cw (n : ℕ) (y : ZMod (F.p n)) (t₁ t₂ : ℝ) : ℤ := ⌈t₂ - ph m n y⌉ - ⌈t₁ - ph m n y⌉

lemma cnt_sub (n : ℕ) (Y : Finset (ZMod (F.p n))) (t₁ t₂ : ℝ) :
    cnt m n Y t₂ - cnt m n Y t₁ = ∑ y ∈ Y, cw m n y t₁ t₂ := by
  rw [cnt, cnt, ← sum_sub_distrib]; rfl

lemma cw_nonneg (n : ℕ) (y : ZMod (F.p n)) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) : 0 ≤ cw m n y t₁ t₂ := by
  rw [cw, sub_nonneg]; exact Int.ceil_mono (by linarith)

lemma cw_mono (n : ℕ) (y : ZMod (F.p n)) {t₁ t₂ s₁ s₂ : ℝ} (h1 : t₁ ≤ s₁) (h2 : s₂ ≤ t₂) :
    cw m n y s₁ s₂ ≤ cw m n y t₁ t₂ := by
  rw [cw, cw]; have := Int.ceil_mono (show t₁ - ph m n y ≤ s₁ - ph m n y by linarith)
  have := Int.ceil_mono (show s₂ - ph m n y ≤ t₂ - ph m n y by linarith); linarith

lemma cnt_mono (n : ℕ) (Y : Finset (ZMod (F.p n))) : Monotone (cnt m n Y) := by
  intro s t h
  have := cnt_sub m n Y s t
  have : 0 ≤ ∑ y ∈ Y, cw m n y s t := sum_nonneg fun y _ => cw_nonneg m n y h
  linarith

lemma cnt_add_one (n : ℕ) (Y : Finset (ZMod (F.p n))) (t : ℝ) :
    cnt m n Y (t + 1) = cnt m n Y t + Y.card := by
  rw [cnt, cnt, card_eq_sum_ones, Nat.cast_sum, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [show t + 1 - ph m n y = t - ph m n y + (1 : ℤ) by push_cast; ring, Int.ceil_add_intCast]; simp

lemma cnt_abs_le (n : ℕ) (Y : Finset (ZMod (F.p n))) (t : ℝ) :
    |(cnt m n Y t : ℝ)| ≤ F.p n * (|t| + 2) := by
  haveI : NeZero (F.p n) := ⟨(p_pos n).ne'⟩
  rw [cnt]; push_cast
  calc |∑ a ∈ Y, (⌈t - ph m n a⌉ : ℝ)| ≤ ∑ a ∈ Y, |(⌈t - ph m n a⌉ : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Y, (|t| + 2) := by
        refine sum_le_sum fun a _ => ?_
        have h1 := Int.le_ceil (t - ph m n a)
        have h2 := Int.ceil_lt_add_one (t - ph m n a)
        have h3 := ph_nonneg m n a
        have h4 := ph_lt_one m n a
        rw [abs_le]; constructor <;> cases abs_cases t <;> linarith
    _ = Y.card * (|t| + 2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ F.p n * (|t| + 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : Y.card ≤ F.p n := by
          calc Y.card ≤ (Finset.univ : Finset (ZMod (F.p n))).card := card_le_univ _
            _ = F.p n := by rw [card_univ, ZMod.card]
        exact_mod_cast this

/-- **Grid identity** (Hermite): for `m n ≠ 0`, `cnt univ t = ⌈t p⌉`. -/
theorem cnt_univ (n : ℕ) (hm : m n ≠ 0) (t : ℝ) :
    haveI : NeZero (F.p n) := ⟨(p_pos n).ne'⟩
    cnt m n Finset.univ t = ⌈t * F.p n⌉ := by
  haveI : NeZero (F.p n) := ⟨(p_pos n).ne'⟩
  letI := F.fact n
  rw [cnt]
  have e1 : ∑ a : ZMod (F.p n), ⌈t - ph m n a⌉ = ∑ b : ZMod (F.p n), ⌈t - (b.val : ℝ) / F.p n⌉ := by
    exact Fintype.sum_equiv (Equiv.mulLeft₀ (m n) hm) _ _ (fun a => rfl)
  rw [e1]
  have e2 : ∑ b : ZMod (F.p n), ⌈t - (b.val : ℝ) / F.p n⌉ =
      ∑ v ∈ (Finset.univ : Finset (ZMod (F.p n))).image ZMod.val, ⌈t - (v : ℝ) / F.p n⌉ := by
    rw [sum_image (fun x _ y _ h => ZMod.val_injective _ h)]
  have e3 : (Finset.univ : Finset (ZMod (F.p n))).image ZMod.val = range (F.p n) := by
    apply eq_of_subset_of_card_le
    · intro v hv; obtain ⟨b, -, rfl⟩ := mem_image.1 hv; exact mem_range.2 (ZMod.val_lt b)
    · rw [card_image_of_injective _ (ZMod.val_injective _), card_univ, ZMod.card, card_range]
  rw [e2, e3, sum_ceil_range (p_pos n)]

/-- Window counts are invariant under integer shifts of the window. -/
lemma cw_shift (n : ℕ) (y : ZMod (F.p n)) (t₁ t₂ : ℝ) (j : ℤ) :
    cw m n y (t₁ + j) (t₂ + j) = cw m n y t₁ t₂ := by
  rw [cw, cw, show t₂ + j - ph m n y = t₂ - ph m n y + j by ring,
    show t₁ + j - ph m n y = t₁ - ph m n y + j by ring, Int.ceil_add_intCast, Int.ceil_add_intCast]; ring

/-- Window count of a translate. -/
lemma cw_add (n : ℕ) (a b : ZMod (F.p n)) (t₁ t₂ : ℝ) :
    cw m n (a + b) (t₁ + ph m n a) (t₂ + ph m n a) = cw m n b t₁ t₂ := by
  obtain ⟨k, hk⟩ := ph_add m n a b
  rw [cw, cw, hk, show t₂ + ph m n a - (ph m n a + ph m n b + k) = t₂ - ph m n b + (-k : ℤ) by
    push_cast; ring, show t₁ + ph m n a - (ph m n a + ph m n b + k) = t₁ - ph m n b + (-k : ℤ) by
    push_cast; ring, Int.ceil_add_intCast, Int.ceil_add_intCast]; ring

/-- **Domination, finite form.** If `a + Y ⊆ Z` and the window `[s₁,s₂)` shifted by the phase of
`a` (up to an integer) lies in `[t₁,t₂)`, the count of `Y` in `[s₁,s₂)` is at most that of `Z` in
`[t₁,t₂)`. -/
theorem cnt_dom (n : ℕ) (Y Z : Finset (ZMod (F.p n))) (a : ZMod (F.p n))
    (hYZ : ∀ y ∈ Y, a + y ∈ Z) {s₁ s₂ t₁ t₂ : ℝ} (hs : s₁ ≤ s₂) (j : ℤ)
    (h1 : t₁ ≤ s₁ + ph m n a + j) (h2 : s₂ + ph m n a + j ≤ t₂) :
    cnt m n Y s₂ - cnt m n Y s₁ ≤ cnt m n Z t₂ - cnt m n Z t₁ := by
  rw [cnt_sub, cnt_sub]
  have ht : t₁ ≤ t₂ := by linarith
  calc ∑ y ∈ Y, cw m n y s₁ s₂ = ∑ y ∈ Y, cw m n (a + y) (s₁ + ph m n a) (s₂ + ph m n a) :=
        sum_congr rfl fun y _ => (cw_add m n a y s₁ s₂).symm
    _ ≤ ∑ y ∈ Y, cw m n (a + y) t₁ t₂ := by
        refine sum_le_sum fun y _ => ?_
        rw [← cw_shift m n (a + y) (s₁ + ph m n a) (s₂ + ph m n a) j]
        exact cw_mono m n _ h1 h2
    _ = ∑ z ∈ Y.image (a + ·), cw m n z t₁ t₂ := by
        rw [sum_image (fun x _ y _ h => add_left_cancel h)]
    _ ≤ ∑ z ∈ Z, cw m n z t₁ t₂ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro z hz; obtain ⟨y, hy, rfl⟩ := mem_image.1 hz; exact hYZ y hy
        · intro z _ _; exact cw_nonneg m n z ht

/-- Window count of a reflected residue `z - b`, compared with a window for `b`. -/
lemma cw_sub_ge (n : ℕ) (z b : ZMod (F.p n)) {t₁ t₂ s₁ s₂ : ℝ} (j : ℤ)
    (h1 : ph m n z + j - t₂ < s₁) (h2 : s₂ ≤ ph m n z + j - t₁) :
    cw m n b s₁ s₂ ≤ cw m n (z - b) t₁ t₂ := by
  obtain ⟨k, hk⟩ := ph_sub m n z b
  rw [cw, cw, hk]
  set φ := ph m n b
  set c := ph m n z
  -- `⌈w⌉ = -⌊-w⌋`
  have e2 : ⌈t₂ - (c - φ + k)⌉ = -⌊c + j - t₂ - φ⌋ + (j - k) := by
    rw [show t₂ - (c - φ + k) = -(c + j - t₂ - φ) + ((j - k : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_add_intCast, Int.ceil_neg]
  have e1 : ⌈t₁ - (c - φ + k)⌉ = -⌊c + j - t₁ - φ⌋ + (j - k) := by
    rw [show t₁ - (c - φ + k) = -(c + j - t₁ - φ) + ((j - k : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_add_intCast, Int.ceil_neg]
  rw [e1, e2]
  have f1 : ⌈s₂ - φ⌉ - 1 ≤ ⌊c + j - t₁ - φ⌋ := by
    apply Int.le_floor.2; push_cast
    have := Int.ceil_lt_add_one (s₂ - φ); linarith
  have f2 : ⌊c + j - t₂ - φ⌋ < ⌈s₁ - φ⌉ := by
    have := Int.floor_le (c + j - t₂ - φ)
    have := Int.le_ceil (s₁ - φ)
    exact_mod_cast (show (⌊c + j - t₂ - φ⌋ : ℝ) < ⌈s₁ - φ⌉ by linarith)
  omega

/-- **Holes, finite form.** If `z ∉ X + Y`, then the counts of `X` in `[t₁,t₂)` and of `Y` in a
window inside the reflected window `(ph z + j - t₂, ph z + j - t₁]` total at most the grid count. -/
theorem cnt_hole (n : ℕ) (hm : m n ≠ 0) (X Y : Finset (ZMod (F.p n))) (z : ZMod (F.p n))
    (hz : z ∉ X + Y) {t₁ t₂ s₁ s₂ : ℝ} (ht : t₁ ≤ t₂) (j : ℤ)
    (h1 : ph m n z + j - t₂ < s₁) (h2 : s₂ ≤ ph m n z + j - t₁) :
    (cnt m n X t₂ - cnt m n X t₁) + (cnt m n Y s₂ - cnt m n Y s₁) ≤
      ⌈t₂ * F.p n⌉ - ⌈t₁ * F.p n⌉ := by
  haveI : NeZero (F.p n) := ⟨(p_pos n).ne'⟩
  rw [← cnt_univ m n hm, ← cnt_univ m n hm, cnt_sub, cnt_sub, cnt_sub]
  have hdisj : Disjoint X (Y.image (z - ·)) := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    obtain ⟨b, hbY, rfl⟩ := mem_image.1 ha'
    exact hz (by simpa using add_mem_add ha hbY)
  calc (∑ y ∈ X, cw m n y t₁ t₂) + ∑ y ∈ Y, cw m n y s₁ s₂
      ≤ (∑ y ∈ X, cw m n y t₁ t₂) + ∑ y ∈ Y, cw m n (z - y) t₁ t₂ := by
        gcongr with y hy; exact cw_sub_ge m n z y j h1 h2
    _ = ∑ y ∈ X ∪ Y.image (z - ·), cw m n y t₁ t₂ := by
        rw [sum_union hdisj, sum_image (fun x _ y _ h => sub_right_injective h)]
    _ ≤ ∑ y : ZMod (F.p n), cw m n y t₁ t₂ :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => cw_nonneg m n y ht

/-- No residue of `Y` with a lift in `[t₁,t₂)`: count zero. -/
lemma cnt_eq_of_none (n : ℕ) (Y : Finset (ZMod (F.p n))) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (h : ∀ y ∈ Y, ∀ j : ℤ, ¬ (t₁ ≤ ph m n y + j ∧ ph m n y + j < t₂)) :
    cnt m n Y t₂ = cnt m n Y t₁ := by
  have := cnt_sub m n Y t₁ t₂
  have h0 : ∑ y ∈ Y, cw m n y t₁ t₂ = 0 := by
    refine sum_eq_zero fun y hy => ?_
    rw [cw]
    by_contra hne
    have hle := Int.ceil_mono (show t₁ - ph m n y ≤ t₂ - ph m n y by linarith)
    have hlt : ⌈t₁ - ph m n y⌉ < ⌈t₂ - ph m n y⌉ := by omega
    apply h y hy ⌈t₁ - ph m n y⌉
    constructor
    · linarith [Int.le_ceil (t₁ - ph m n y)]
    · have := Int.lt_ceil.1 hlt; linarith
  linarith

/-! ### Extremal failures: saturation and solved smaller trios -/

section Ext
variable {p : ℕ} [Fact p.Prime]

lemma delta_nonneg (r : ℤ) (X Y Z : Finset (ZMod p)) : 0 ≤ delta r X Y Z := by
  unfold delta; split_ifs <;> norm_num

lemma delta_le_one (r : ℤ) (X Y Z : Finset (ZMod p)) : delta r X Y Z ≤ 1 := by
  unfold delta; split_ifs <;> norm_num

lemma coveredBy_mono {d : ZMod p} {L L' : ℤ} {X X' : Finset (ZMod p)} (hL : L ≤ L')
    (hX : X ⊆ X') (h : CoveredBy d L X') : CoveredBy d L' X := by
  obtain ⟨a, n, hn, hs⟩ := h
  exact ⟨a, n, hn.trans hL, hX.trans hs⟩

/-- An admissible trio of smaller excess than an extremal failure is solved. -/
theorem solved_of_lt {A B C A' B' C' : Finset (ZMod p)} (h : Extremal A B C)
    (h' : Admissible A' B' C') (hr : trioR A' B' C' < trioR A B C) :
    Solved (trioR A' B' C') A' B' C' := by
  by_contra hs
  have := h.least A' B' C' ⟨h', hs⟩
  omega

/-- Admissibility from sizes `≥ r + 4`. -/
theorem admissible_of {A B C : Finset (ZMod p)} (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hav : Avoids A B C) (h1 : trioR A B C + 4 ≤ A.card) (h2 : trioR A B C + 4 ≤ B.card)
    (h3 : trioR A B C + 4 ≤ C.card) : Admissible A B C := by
  refine ⟨hA, hB, hC, hav, ?_, ?_, ?_⟩ <;>
  · have := delta_le_one (trioR A B C) A B C
    have := delta_le_one (trioR A B C) B A C
    have := delta_le_one (trioR A B C) C A B
    linarith

/-- **Saturation**: `|A + B| + |C| = p` for an extremal failure. -/
theorem sat_card {A B C : Finset (ZMod p)} (h : Extremal A B C) : (A + B).card + C.card = p := by
  obtain ⟨⟨hA, hB, hC, hav, hcA, hcB, hcC⟩, hns⟩ := h.bad
  set C' : Finset (ZMod p) := ((A + B)ᶜ).image (fun x => -x) with hC'
  have hCC' : C ⊆ C' := by
    intro c hc
    rw [hC', mem_image]
    refine ⟨-c, ?_, neg_neg c⟩
    rw [mem_compl]
    intro hm
    obtain ⟨a, ha, b, hb, hab⟩ := mem_add.1 hm
    exact hav a ha b hb c hc (by rw [hab]; ring)
  have hcard' : C'.card = p - (A + B).card := by
    rw [hC', card_image_of_injective _ neg_injective, card_compl, ZMod.card]
  have hle : (A + B).card + C.card ≤ p := by
    have := card_le_card hCC'
    have : (A + B).card ≤ p := by
      calc (A + B).card ≤ (Finset.univ : Finset (ZMod p)).card := card_le_univ _
        _ = p := by rw [card_univ, ZMod.card]
    omega
  by_contra hne
  have hlt : (A + B).card + C.card < p := lt_of_le_of_ne hle hne
  have hcard'' : C.card < C'.card := by omega
  have hav' : Avoids A B C' := by
    intro a ha b hb c hc h0
    rw [hC', mem_image] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    rw [mem_compl] at hx
    apply hx
    rw [show x = a + b by linear_combination -h0]
    exact add_mem_add ha hb
  have hr' : trioR A B C' < trioR A B C := by
    unfold trioR; have : (C.card : ℤ) < C'.card := by exact_mod_cast hcard''
    linarith
  have hδA := delta_nonneg (trioR A B C) A B C
  have hδB := delta_nonneg (trioR A B C) B A C
  have hδC := delta_nonneg (trioR A B C) C A B
  have hadm : Admissible A B C' := by
    have : (C.card : ℤ) < C'.card := by exact_mod_cast hcard''
    apply admissible_of hA hB (hC.mono hCC') hav' <;> linarith
  obtain ⟨d, hd, h1, h2, h3⟩ := solved_of_lt h hadm hr'
  apply hns
  refine ⟨d, hd, coveredBy_mono (by linarith) subset_rfl h1, coveredBy_mono (by linarith) subset_rfl h2,
    coveredBy_mono ?_ hCC' h3⟩
  unfold trioR; ring_nf; rfl

end Ext

/-! ### Limits along the ultrafilter -/

/-- Limit along the fixed ultrafilter (any value if the sequence is unbounded). -/
noncomputable def ulim (f : ℕ → ℝ) : ℝ := limUnder (Uf) f

theorem tendsto_ulim {f : ℕ → ℝ} (M : ℝ) (hM : ∀ᶠ n in Uf, |f n| ≤ M) :
    Tendsto f Uf (𝓝 (ulim f)) := by
  apply tendsto_nhds_limUnder
  set U : Ultrafilter ℕ := hyperfilter ℕ
  have hK : IsCompact (Set.Icc (-M) M) := isCompact_Icc
  have hmem : Set.Icc (-M) M ∈ U.map f := by
    show f ⁻¹' Set.Icc (-M) M ∈ (U : Filter ℕ)
    filter_upwards [hM] with n hn
    exact abs_le.1 hn
  obtain ⟨x, -, hx⟩ := hK.ultrafilter_le_nhds (U.map f) (le_principal_iff.2 hmem)
  exact ⟨x, hx⟩

lemma tendsto_p : Tendsto (fun n => (F.p n : ℝ)) Uf atTop := by
  have h1 : Tendsto F.p atTop atTop := F.mono.tendsto_atTop
  have h2 : (Uf : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  exact tendsto_natCast_atTop_atTop.comp (h1.mono_left h2)

lemma eventually_p_gt (K : ℝ) : ∀ᶠ n in Uf, K < F.p n := tendsto_p.eventually_gt_atTop K

end BridgePlan.Above
