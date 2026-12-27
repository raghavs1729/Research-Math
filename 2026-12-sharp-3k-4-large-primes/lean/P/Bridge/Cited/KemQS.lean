import P.Bridge.Finite.LNamed

/-!
# Kemperman, residue form: quasi-stable critical pairs (lemma QS)

Residue sets modulo `n` are finite sets of integers in `[0, n)` (as in the finite block); for `k ∣ n`
the classes modulo `k` are the cosets of the subgroup `kℤ/nℤ` of order `n / k`.

`FullOut n k P x0`: `P` is full over every class modulo `k` that it meets, except the class of `x0`.

**Lemma QS** (`qs_uniq`, `qs_crit`): if `(P, Q)` is critical (`|P + Q| = |P| + |Q| − 1` in `ℤ/n`), the sum
is aperiodic, and `P`, `Q` are full outside the classes of `x0 ∈ P`, `y0 ∈ Q` modulo a proper divisor
`k`, then the class of `x0 + y0` is uniquely represented modulo `k` and the images modulo `k` form a
critical pair. These are the two remaining clauses of the quasi-periodic alternative of
`Finite.KempermanHyp`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited

open BridgePlan.Finite

/-- `P` is full over the classes modulo `k` that it meets, except the class of `x0`. -/
def FullOut (n k : ℤ) (P : Finset ℤ) (x0 : ℤ) : Prop :=
  ∀ x ∈ P, x % k ≠ x0 % k → ∀ x', 0 ≤ x' → x' < n → x' % k = x % k → x' ∈ P

/-- The full class of `c` modulo `k` inside `[0, n)`. -/
def cls (n k c : ℤ) : Finset ℤ := (Ico 0 n).filter (fun x => x % k = c)

theorem card_cls {n k c : ℤ} (hk : 0 < k) (hkn : k ∣ n) (hn : 0 < n) (hc0 : 0 ≤ c) (hck : c < k) :
    ((cls n k c).card : ℤ) = n / k := by
  obtain ⟨h, rfl⟩ := hkn
  have hh : 0 < h := by
    by_contra hc; push Not at hc
    have : k * h ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.le hc
    omega
  rw [Int.mul_ediv_cancel_left _ hk.ne']
  have : cls (k * h) k c = (range h.toNat).image (fun i : ℕ => c + (i : ℤ) * k) := by
    ext x
    simp only [cls, mem_filter, mem_Ico, mem_image, mem_range]
    constructor
    · rintro ⟨⟨h0, h1⟩, hx⟩
      refine ⟨(x / k).toNat, ?_, ?_⟩
      · have : x / k < h := by
          rw [Int.ediv_lt_iff_lt_mul hk]; linarith [mul_comm k h]
        have : 0 ≤ x / k := Int.ediv_nonneg h0 hk.le
        omega
      · have : 0 ≤ x / k := Int.ediv_nonneg h0 hk.le
        rw [Int.toNat_of_nonneg this, ← hx]
        have := Int.emod_add_mul_ediv x k
        linarith [mul_comm k (x / k)]
    · rintro ⟨i, hi, rfl⟩
      have hi' : (i : ℤ) < h := by omega
      refine ⟨⟨by positivity, ?_⟩, ?_⟩
      · have : ((i : ℤ) + 1) * k ≤ h * k := mul_le_mul_of_nonneg_right (by omega) hk.le
        nlinarith
      · rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hc0 hck]
  rw [this, card_image_of_injective]
  · simp; omega
  · intro i j e
    have : (i : ℤ) * k = (j : ℤ) * k := by simpa using e
    exact_mod_cast mul_right_cancel₀ hk.ne' this

theorem resid_resid' (X : Finset ℤ) {N l : ℤ} (hNl : N ∣ l) : resid (resid X l) N = resid X N := by
  ext s
  simp only [mem_resid]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (Int.emod_emod_of_dvd x hNl).symm⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x % l, ⟨x, hx, rfl⟩, Int.emod_emod_of_dvd x hNl⟩

theorem emod_emod' {n k : ℤ} (hkn : k ∣ n) (z : ℤ) : z % n % k = z % k :=
  Int.emod_emod_of_dvd z hkn

/-- A set full outside the class `c0` (which it meets): `|X| = (n/k)(|X mod k| − 1) + |X ∩ c0|`. -/
theorem card_split {n k c0 : ℤ} {X : Finset ℤ} (hk : 0 < k) (hkn : k ∣ n) (hn : 0 < n)
    (hX : ∀ x ∈ X, 0 ≤ x ∧ x < n) (hc0 : c0 ∈ resid X k)
    (hfull : ∀ x ∈ X, x % k ≠ c0 → ∀ x', 0 ≤ x' → x' < n → x' % k = x % k → x' ∈ X) :
    (X.card : ℤ) = n / k * ((resid X k).card - 1) + (X.filter (fun x => x % k = c0)).card := by
  have hsum := card_eq_sum_card_image (fun x : ℤ => x % k) X
  have hfib : ∀ c ∈ resid X k, c ≠ c0 → (X.filter (fun x => x % k = c)).card = (cls n k c).card := by
    intro c hc hne
    congr 1
    ext x
    simp only [mem_filter, cls, mem_Ico]
    obtain ⟨y, hy, rfl⟩ := mem_resid.1 hc
    constructor
    · rintro ⟨hx, e⟩; exact ⟨hX x hx, e⟩
    · rintro ⟨⟨h0, h1⟩, e⟩
      exact ⟨hfull y hy hne x h0 h1 e, e⟩
  have hcls : ∀ c ∈ resid X k, ((cls n k c).card : ℤ) = n / k := fun c hc =>
    card_cls hk hkn hn (resid_bd hk hc).1 (resid_bd hk hc).2
  change X.card = ∑ c ∈ resid X k, (X.filter (fun x => x % k = c)).card at hsum
  rw [← add_sum_erase _ _ hc0] at hsum
  have : ∑ c ∈ (resid X k).erase c0, (X.filter (fun x => x % k = c)).card =
      ∑ c ∈ (resid X k).erase c0, (n / k).toNat := by
    refine sum_congr rfl fun c hc => ?_
    obtain ⟨hne, hc'⟩ := mem_erase.1 hc
    rw [hfib c hc' hne]
    have := hcls c hc'
    omega
  rw [this, sum_const, card_erase_of_mem hc0, smul_eq_mul] at hsum
  have hnk : 0 ≤ n / k := Int.ediv_nonneg hn.le hk.le
  have h1 : 1 ≤ (resid X k).card := card_pos.2 ⟨c0, hc0⟩
  rw [hsum]
  push_cast [Nat.cast_sub h1]
  rw [Int.toNat_of_nonneg hnk]
  ring

/-- The fibre of a class has at most `n/k` elements. -/
theorem card_fib_le {n k c : ℤ} {X : Finset ℤ} (hk : 0 < k) (hkn : k ∣ n) (hn : 0 < n)
    (hX : ∀ x ∈ X, 0 ≤ x ∧ x < n) (hc0 : 0 ≤ c) (hck : c < k) :
    ((X.filter (fun x => x % k = c)).card : ℤ) ≤ n / k := by
  rw [← card_cls hk hkn hn hc0 hck]
  exact_mod_cast card_le_card fun x hx => by
    obtain ⟨hx, e⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨mem_Ico.2 (hX x hx), e⟩

section QS

variable {n k x0 y0 : ℤ} {P Q : Finset ℤ}

/-- Shift by `k` inside a full class. -/
theorem shift_mem (hk : 0 < k) (hkn : k ∣ n) (hn : 0 < n) (hfP : FullOut n k P x0)
    {x : ℤ} (hx : x ∈ P) (hxe : x % k ≠ x0 % k) {z : ℤ} (hz : z % k = x % k) : z % n ∈ P :=
  hfP x hx hxe _ (Int.emod_nonneg _ hn.ne') (Int.emod_lt_of_pos _ hn) (by rw [emod_emod' hkn, hz])

/-- A sum `x + y + k` (mod `n`) is again a sum, as soon as it has some representation. -/
theorem shift_sum {x y : ℤ} (h : ∃ x' ∈ P, ∃ y' ∈ Q, (x' + y') % n = (x + y + k) % n) :
    ((x + y) % n + k) % n ∈ resid (P + Q) n := by
  obtain ⟨x', hx', y', hy', e⟩ := h
  refine mem_resid.2 ⟨x' + y', add_mem_add hx' hy', ?_⟩
  rw [e, Int.emod_add_emod]

/-- The modular step used twice in `qs_uniq`. -/
theorem modk_step {x y x0 y0 x1 y1 : ℤ} (hx : x % k = x0 % k) (hy : y % k = y0 % k)
    (he : (x1 + y1) % k = (x0 + y0) % k) : (x + y + k - y1) % k = x1 % k := by
  have d1 := (show x ≡ x0 [ZMOD k] from hx).dvd
  have d2 := (show y ≡ y0 [ZMOD k] from hy).dvd
  have d3 := (show x1 + y1 ≡ x0 + y0 [ZMOD k] from he).dvd
  apply Int.ModEq.eq
  apply Int.modEq_of_dvd
  have : x1 - (x + y + k - y1) = (x0 - x) + (y0 - y) - (x0 + y0 - (x1 + y1)) - k := by ring
  rw [this]
  exact dvd_sub (dvd_sub (dvd_add d1 d2) d3) (dvd_refl k)

/-- **QS (i)**: the class of `x0 + y0` is uniquely represented modulo `k`. -/
theorem qs_uniq (hk : 0 < k) (hkn : k < n) (hkd : k ∣ n) (hn : 0 < n)
    (hfP : FullOut n k P x0) (hfQ : FullOut n k Q y0) (hap : Aper n (resid (P + Q) n)) :
    ∀ x ∈ P, ∀ y ∈ Q, (x + y) % k = (x0 + y0) % k → x % k = x0 % k ∧ y % k = y0 % k := by
  intro x1 hx1 y1 hy1 e1
  by_contra hne
  obtain ⟨s, hs, hs'⟩ := hap k hk hkn
  apply hs'
  obtain ⟨_, hw, rfl⟩ := mem_resid.1 hs
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hw
  apply shift_sum
  by_cases hxe : x % k = x0 % k
  · by_cases hye : y % k = y0 % k
    · by_cases hx1e : x1 % k = x0 % k
      · have hy1e : y1 % k ≠ y0 % k := fun h => hne ⟨hx1e, h⟩
        refine ⟨x1, hx1, (x + y + k - x1) % n,
          shift_mem hk hkd hn hfQ hy1 hy1e (by
            have h := modk_step (x0 := y0) (y0 := x0) (x1 := y1) (y1 := x1) hye hxe
              (by rw [add_comm y1, add_comm y0]; exact e1)
            rw [show x + y + k - x1 = y + x + k - x1 by ring]; exact h), ?_⟩
        rw [Int.add_emod_emod]; congr 1; ring
      · refine ⟨(x + y + k - y1) % n, shift_mem hk hkd hn hfP hx1 hx1e (modk_step hxe hye e1),
          y1, hy1, ?_⟩
        rw [Int.emod_add_emod]; congr 1; ring
    · refine ⟨x, hx, (y + k) % n, shift_mem hk hkd hn hfQ hy hye (by simp), ?_⟩
      rw [Int.add_emod_emod]; congr 1; ring
  · refine ⟨(x + k) % n, shift_mem hk hkd hn hfP hx hxe (by simp), y, hy, ?_⟩
    rw [Int.emod_add_emod]; congr 1; ring

set_option maxHeartbeats 800000 in
/-- **QS (ii)**: the images modulo `k` form a critical pair. -/
theorem qs_crit (hk : 0 < k) (hkn : k < n) (hkd : k ∣ n) (hn : 0 < n)
    (hP : ∀ x ∈ P, 0 ≤ x ∧ x < n) (hQ : ∀ y ∈ Q, 0 ≤ y ∧ y < n) (hx0 : x0 ∈ P) (hy0 : y0 ∈ Q)
    (hfP : FullOut n k P x0) (hfQ : FullOut n k Q y0) (hap : Aper n (resid (P + Q) n))
    (hcr : ((resid (P + Q) n).card : ℤ) + 1 = P.card + Q.card) :
    ((resid (resid P k + resid Q k) k).card : ℤ) + 1 = (resid P k).card + (resid Q k).card := by
  have huq := qs_uniq hk hkn hkd hn hfP hfQ hap
  set S := resid (P + Q) n with hSdef
  set c := (x0 + y0) % k with hc
  have hSb : ∀ s ∈ S, 0 ≤ s ∧ s < n := fun s hs => resid_bd hn hs
  have hcS : c ∈ resid S k :=
    mem_resid.2 ⟨(x0 + y0) % n, mem_resid.2 ⟨x0 + y0, add_mem_add hx0 hy0, rfl⟩, emod_emod' hkd _⟩
  have hSfull : ∀ s ∈ S, s % k ≠ c → ∀ s', 0 ≤ s' → s' < n → s' % k = s % k → s' ∈ S := by
    intro s hs hsc s' h0 h1 e
    obtain ⟨_, hw, rfl⟩ := mem_resid.1 hs
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hw
    rw [emod_emod' hkd] at hsc e
    have hnot : ¬ (x % k = x0 % k ∧ y % k = y0 % k) := by
      rintro ⟨h1, h2⟩; apply hsc; rw [hc, Int.add_emod, h1, h2, ← Int.add_emod]
    refine mem_resid.2 ?_
    by_cases hxe : x % k = x0 % k
    · have hye : y % k ≠ y0 % k := fun h => hnot ⟨hxe, h⟩
      refine ⟨x + (s' - x) % n, add_mem_add hx (shift_mem hk hkd hn hfQ hy hye ?_), ?_⟩
      · apply Int.ModEq.eq; apply Int.modEq_of_dvd
        have := (show s' ≡ x + y [ZMOD k] from e).dvd
        have : y - (s' - x) = (x + y - s') := by ring
        rw [this]; exact (show s' ≡ x + y [ZMOD k] from e).dvd
      · rw [Int.add_emod_emod, add_sub_cancel, Int.emod_eq_of_lt h0 h1]
    · refine ⟨(s' - y) % n + y, add_mem_add (shift_mem hk hkd hn hfP hx hxe ?_) hy, ?_⟩
      · apply Int.ModEq.eq; apply Int.modEq_of_dvd
        have : x - (s' - y) = (x + y - s') := by ring
        rw [this]; exact (show s' ≡ x + y [ZMOD k] from e).dvd
      · rw [Int.emod_add_emod, sub_add_cancel, Int.emod_eq_of_lt h0 h1]
  have hx0P : x0 % k ∈ resid P k := mem_resid.2 ⟨x0, hx0, rfl⟩
  have hy0Q : y0 % k ∈ resid Q k := mem_resid.2 ⟨y0, hy0, rfl⟩
  have eP := card_split hk hkd hn hP hx0P (fun x hx hxe => hfP x hx hxe)
  have eQ := card_split hk hkd hn hQ hy0Q (fun y hy hye => hfQ y hy hye)
  have eS := card_split hk hkd hn hSb hcS hSfull
  set P0 := P.filter (fun x => x % k = x0 % k)
  set Q0 := Q.filter (fun y => y % k = y0 % k)
  set S0 := S.filter (fun s => s % k = c)
  have hP0 : 1 ≤ (P0.card : ℤ) := by exact_mod_cast card_pos.2 ⟨x0, (mem_filter.2 ⟨hx0, rfl⟩ : x0 ∈ P0)⟩
  have hQ0 : 1 ≤ (Q0.card : ℤ) := by exact_mod_cast card_pos.2 ⟨y0, (mem_filter.2 ⟨hy0, rfl⟩ : y0 ∈ Q0)⟩
  have hck : 0 ≤ c ∧ c < k := ⟨Int.emod_nonneg _ hk.ne', Int.emod_lt_of_pos _ hk⟩
  have hS0h := card_fib_le (X := S) hk hkd hn hSb hck.1 hck.2
  have hP0h := card_fib_le (X := P) hk hkd hn hP (Int.emod_nonneg x0 hk.ne') (Int.emod_lt_of_pos x0 hk)
  have hQ0h := card_fib_le (X := Q) hk hkd hn hQ (Int.emod_nonneg y0 hk.ne') (Int.emod_lt_of_pos y0 hk)
  -- translates of `P0`, `Q0` lie in `S0`
  have hinj : ∀ (t : ℤ) (X : Finset ℤ), (∀ x ∈ X, 0 ≤ x ∧ x < n) →
      Set.InjOn (fun x => (x + t) % n) (X : Set ℤ) := by
    intro t X hX a ha b hb e
    have hab := (show a + t ≡ b + t [ZMOD n] from e)
    have := Int.ModEq.add_right_cancel' t hab
    have ha' := hX a ha; have hb' := hX b hb
    rwa [Int.ModEq, Int.emod_eq_of_lt ha'.1 ha'.2, Int.emod_eq_of_lt hb'.1 hb'.2] at this
  have hPS : (P0.card : ℤ) ≤ S0.card := by
    rw [← card_image_of_injOn (hinj y0 P0 fun x hx => hP x (mem_filter.1 hx).1)]
    refine Nat.cast_le.2 (card_le_card fun s hs => ?_)
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hs
    obtain ⟨hx, e⟩ := mem_filter.1 hx
    refine mem_filter.2 ⟨mem_resid.2 ⟨x + y0, add_mem_add hx hy0, rfl⟩, ?_⟩
    rw [emod_emod' hkd, hc, Int.add_emod, e, ← Int.add_emod]
  have hQS : (Q0.card : ℤ) ≤ S0.card := by
    rw [← card_image_of_injOn (hinj x0 Q0 fun y hy => hQ y (mem_filter.1 hy).1)]
    refine Nat.cast_le.2 (card_le_card fun s hs => ?_)
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hs
    obtain ⟨hy, e⟩ := mem_filter.1 hy
    refine mem_filter.2 ⟨mem_resid.2 ⟨x0 + y, add_mem_add hx0 hy, by rw [add_comm]⟩, ?_⟩
    rw [emod_emod' hkd, hc, Int.add_emod, e, ← Int.add_emod, add_comm]
  have hres : resid (resid P k + resid Q k) k = resid S k := by
    rw [resid_add, hSdef, resid_resid' _ hkd]
  rw [hres]
  set h := n / k
  set a := ((resid P k).card : ℤ)
  set b := ((resid Q k).card : ℤ)
  set d := ((resid S k).card : ℤ)
  have hh : 0 ≤ h := by linarith
  rcases lt_trichotomy d (a + b - 1) with hlt | heq | hgt
  · have : h * (d - 1) ≤ h * (a + b - 3) := mul_le_mul_of_nonneg_left (by linarith) hh
    nlinarith
  · linarith
  · have : h * (a + b - 1) ≤ h * (d - 1) := mul_le_mul_of_nonneg_left (by linarith) hh
    nlinarith

end QS

end BridgePlan.Cited
