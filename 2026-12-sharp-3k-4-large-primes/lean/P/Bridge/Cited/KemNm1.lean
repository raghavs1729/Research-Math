import P.Bridge.Cited.KemPer

/-!
# Kemperman, residue form: the case `|P + Q| = n − 1` with a uniquely represented element

Let `z` be the missing residue and `g = z − (x0 + y0)`. Then `Q = [0, n) ∖ (z − P)` and `x0` is the only
`p ∈ P` with `p + g ∉ P`. If `gcd(g, n) = 1`, `P` is one `g`-run ending at `x0` and `P`, `Q` are
progressions of difference `−g` (`ap_of_key`, `q_ap`). Otherwise `k = gcd(g, n)` is a proper divisor,
`P` and `Q` are full outside the classes of `x0`, `y0` modulo `k` (orbits of `+g` fill the classes),
and lemma QS gives the rest.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Cited

open BridgePlan.Finite

/-- Residues `x + i d` (`i < n`) are distinct when `gcd(d, n) = 1`. -/
theorem inj_ap {n x d : ℤ} (hd : Int.gcd n d = 1) {i j : ℕ} (hi : (i : ℤ) < n) (hj : (j : ℤ) < n)
    (e : (x + i * d) % n = (x + j * d) % n) : i = j := by
  have h1 := (show x + i * d ≡ x + j * d [ZMOD n] from e).dvd
  have h2 : n ∣ ((j : ℤ) - i) * d := by
    have : x + j * d - (x + i * d) = ((j : ℤ) - i) * d := by ring
    rwa [this] at h1
  obtain ⟨t, ht⟩ := Int.dvd_of_dvd_mul_left_of_gcd_one h2 hd
  have hn : 0 < n := lt_of_le_of_lt (by positivity) hi
  rcases lt_trichotomy t 0 with h | h | h
  · have : n * t ≤ n * (-1) := mul_le_mul_of_nonneg_left (by omega) hn.le
    omega
  · rw [h, mul_zero] at ht; omega
  · have : n * 1 ≤ n * t := mul_le_mul_of_nonneg_left (by omega) hn.le
    omega

/-- Every residue is some `x + i d`, `i < n`, when `gcd(d, n) = 1`. -/
theorem surj_ap {n x d : ℤ} (hn : 0 < n) (hd : Int.gcd n d = 1) {y : ℤ} (hy0 : 0 ≤ y) (hy1 : y < n) :
    ∃ i : ℕ, (i : ℤ) < n ∧ (x + i * d) % n = y := by
  have hsub : (range n.toNat).image (fun i : ℕ => (x + i * d) % n) ⊆ Ico 0 n := fun t ht => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 ht
    exact mem_Ico.2 ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩
  have hc : ((range n.toNat).image (fun i : ℕ => (x + i * d) % n)).card = (Ico 0 n).card := by
    rw [card_image_of_injOn, card_range, Int.card_Ico, sub_zero]
    intro i hi j hj e
    simp only [coe_range, Set.mem_Iio] at hi hj
    exact inj_ap hd (by omega) (by omega) e
  have := eq_of_subset_of_card_le hsub hc.ge
  have hy : y ∈ Ico 0 n := mem_Ico.2 ⟨hy0, hy1⟩
  rw [← this] at hy
  obtain ⟨i, hi, e⟩ := mem_image.1 hy
  exact ⟨i, by simp at hi; omega, e⟩

/-- **One run.** If `x0` is the only point of `P` with `p + g ∉ P` and `gcd(g, n) = 1`, then
`P = {x0 − i g : i < J}`. -/
theorem ap_of_key {n g x0 w : ℤ} {P : Finset ℤ} (hn : 0 < n) (hP : ∀ x ∈ P, 0 ≤ x ∧ x < n)
    (hx0 : x0 ∈ P) (hg : Int.gcd n (-g) = 1) (hkey : ∀ p ∈ P, (p + g) % n ∉ P → p = x0)
    (hw0 : 0 ≤ w) (hw1 : w < n) (hwP : w ∉ P) :
    ∃ J : ℕ, (J : ℤ) ≤ n ∧ P = (range J).image (fun i : ℕ => (x0 + i * (-g)) % n) := by
  classical
  set t : ℕ → ℤ := fun i => (x0 + i * (-g)) % n with ht
  have ht0 : t 0 = x0 := by simp [ht, Int.emod_eq_of_lt (hP x0 hx0).1 (hP x0 hx0).2]
  have hstep : ∀ i : ℕ, (t (i + 1) + g) % n = t i := by
    intro i; simp only [ht]; rw [Int.emod_add_emod]; congr 1; push_cast; ring
  obtain ⟨m, hm, hmw⟩ := surj_ap (x := x0) hn hg hw0 hw1
  have ex : ∃ j, t j ∉ P := ⟨m, by rw [ht]; simp only; rw [hmw]; exact hwP⟩
  set J := Nat.find ex with hJdef
  have hJspec : t J ∉ P := Nat.find_spec ex
  have hJmin : ∀ j < J, t j ∈ P := fun j hj => by
    have := Nat.find_min ex hj; push Not at this; exact this
  have hJm : J ≤ m := Nat.find_min' ex (by rw [ht]; simp only; rw [hmw]; exact hwP)
  refine ⟨J, by omega, ?_⟩
  ext p
  simp only [mem_image, mem_range]
  constructor
  · intro hp
    obtain ⟨m', hm', rfl⟩ := surj_ap (x := x0) hn hg (hP p hp).1 (hP p hp).2
    refine ⟨m', ?_, rfl⟩
    by_contra hge; push Not at hge
    set I := (Ico J (m' + 1)).filter (fun i => t i ∉ P)
    have hJI : J ∈ I := mem_filter.2 ⟨mem_Ico.2 ⟨le_rfl, by omega⟩, hJspec⟩
    have hIne : I.Nonempty := ⟨J, hJI⟩
    obtain ⟨i, hiI, hile⟩ : ∃ i ∈ I, ∀ i' ∈ I, i' ≤ i :=
      ⟨I.max' hIne, I.max'_mem hIne, fun i' hi' => I.le_max' _ hi'⟩
    obtain ⟨hi1, hi2⟩ := mem_filter.1 hiI
    obtain ⟨hi1a, hi1b⟩ := mem_Ico.1 hi1
    have him : i < m' := by
      rcases Nat.lt_or_ge i m' with h | h
      · exact h
      · exfalso; have : i = m' := by omega
        rw [this] at hi2; exact hi2 hp
    have hnext : t (i + 1) ∈ P := by
      by_contra hc
      have : i + 1 ∈ I := mem_filter.2 ⟨mem_Ico.2 ⟨by omega, by omega⟩, hc⟩
      have := hile _ this
      omega
    have := hkey _ hnext (by rw [hstep]; exact hi2)
    rw [← ht0] at this
    have := inj_ap hg (by omega) (by omega) this
    omega
  · rintro ⟨j, hj, rfl⟩
    exact hJmin j hj

theorem card_ap {n x d : ℤ} (hd : Int.gcd n d = 1) {J : ℕ} (hJ : (J : ℤ) ≤ n) :
    ((range J).image (fun i : ℕ => (x + i * d) % n)).card = J := by
  rw [card_image_of_injOn, card_range]
  intro i hi j hj e
  simp only [coe_range, Set.mem_Iio] at hi hj
  exact inj_ap hd (by omega) (by omega) e

/-- `Q = [0, n) ∖ (z − P)` is the complementary progression. -/
theorem q_ap {n g z x0 : ℤ} {P Q : Finset ℤ} {J : ℕ} (hn : 0 < n) (hg : Int.gcd n (-g) = 1)
    (hJn : (J : ℤ) ≤ n) (hPJ : P = (range J).image (fun i : ℕ => (x0 + i * (-g)) % n))
    (hQ : Q = (Ico 0 n) \ P.image (fun p => (z - p) % n)) (hcard : (P.card : ℤ) + Q.card = n) :
    Q = (range Q.card).image (fun j : ℕ => (z - x0 + (n - 1) * g + j * (-g)) % n) := by
  have hPc : P.card = J := by rw [hPJ]; exact card_ap hg hJn
  have hg' : Int.gcd n g = 1 := by rwa [Int.gcd_neg] at hg
  have hQc : (Q.card : ℤ) = n - J := by rw [hPc] at hcard; linarith
  symm
  refine eq_of_subset_of_card_le ?_ (by rw [card_ap hg (by omega)])
  intro u hu
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hu
  rw [mem_range] at hj
  rw [hQ, mem_sdiff]
  refine ⟨mem_Ico.2 ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩, fun himg => ?_⟩
  obtain ⟨p, hp, e⟩ := mem_image.1 himg
  rw [hPJ] at hp
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
  rw [mem_range] at hi
  have d1 := (show z - (x0 + i * (-g)) % n ≡ z - x0 + (n - 1) * g + j * (-g) [ZMOD n] from e).dvd
  have d2 := dvd_sub_emod n (x0 + i * (-g))
  have d3 : n ∣ ((n - 1 - j - i : ℤ)) * g := by
    have := dvd_add d1 d2
    have h : z - x0 + (n - 1) * g + j * (-g) - (z - (x0 + i * (-g)) % n) +
        (x0 + i * (-g) - (x0 + i * (-g)) % n) = (n - 1 - j - i : ℤ) * g := by ring
    rwa [h] at this
  have d4 := Int.dvd_of_dvd_mul_left_of_gcd_one d3 hg'
  have := Int.le_of_dvd (by omega) d4
  omega

/-- Orbits of `+g` stay in `P` outside the class of `x0`; with Bézout they fill the classes. -/
theorem fullOut_of_key {n g k a b x0 : ℤ} {P : Finset ℤ} (hn : 0 < n)
    (hP : ∀ x ∈ P, 0 ≤ x ∧ x < n) (hk : 0 < k) (hkg : k ∣ g) (hkn : k ∣ n) (hbez : k = n * b + g * a)
    (hkey : ∀ p ∈ P, (p + g) % n ∉ P → p = x0) : FullOut n k P x0 := by
  have horb : ∀ p ∈ P, p % k ≠ x0 % k → ∀ j : ℕ, (p + j * g) % n ∈ P := by
    intro p hp hpe j
    induction j with
    | zero => simpa [Int.emod_eq_of_lt (hP p hp).1 (hP p hp).2] using hp
    | succ j ih =>
      by_contra hc
      have hq : ((p + j * g) % n + g) % n ∉ P := by
        rw [Int.emod_add_emod]; push_cast at hc; convert hc using 2; ring
      have := hkey _ ih hq
      apply hpe
      rw [← this, emod_emod' hkn]
      obtain ⟨t, ht⟩ := hkg
      rw [ht, show p + j * (k * t) = p + k * (j * t) by ring, Int.add_mul_emod_self_left]
  intro p hp hpe p' h0 h1 e
  obtain ⟨t, ht⟩ : k ∣ p' - p := Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, e, sub_self, Int.zero_emod])
  set j := ((a * t) % n).toNat
  have hj : (j : ℤ) = (a * t) % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')
  have hmem := horb p hp hpe j
  have hd : n ∣ (p + j * g) - p' := by
    rw [hj]
    have h2 := dvd_sub_emod n (a * t)
    have : p + (a * t) % n * g - p' = -((a * t - (a * t) % n) * g) - n * (b * t) := by
      have : p' - p = (n * b + g * a) * t := by rw [ht, hbez]
      linarith [this]
    rw [this]
    exact dvd_sub (dvd_neg.2 (dvd_mul_of_dvd_left h2 _)) (dvd_mul_right _ _)
  have : (p + j * g) % n = p' := by
    rw [show p + j * g = p' + ((p + j * g) - p') by ring, Int.add_emod, Int.emod_eq_zero_of_dvd hd,
      add_zero, Int.emod_emod_of_dvd _ (dvd_refl n), Int.emod_eq_of_lt h0 h1]
  rwa [this] at hmem

set_option maxHeartbeats 3200000 in
/-- **The case `|P + Q| = n − 1`** (with a uniquely represented element). -/
theorem nm1_case {n : ℤ} {P Q : Finset ℤ} {x0 y0 : ℤ} (hn : 0 < n)
    (hP : ∀ x ∈ P, 0 ≤ x ∧ x < n) (hQ : ∀ y ∈ Q, 0 ≤ y ∧ y < n) (hx0 : x0 ∈ P) (hy0 : y0 ∈ Q)
    (hcr : ((resid (P + Q) n).card : ℤ) + 1 = P.card + Q.card)
    (hS1 : ((resid (P + Q) n).card : ℤ) + 1 = n) (hu : UniqRep n P Q x0 y0) :
    (∃ g g' d : ℤ, P = (range P.card).image (fun i : ℕ => (g + i * d) % n) ∧
      Q = (range Q.card).image (fun j : ℕ => (g' + j * d) % n) ∧
      ((P.card + Q.card : ℕ) : ℤ) - 1 ≤ n / (Int.gcd d n : ℤ)) ∨
    ∃ k : ℤ, 2 ≤ k ∧ k < n ∧ k ∣ n ∧ FullOut n k P x0 ∧ FullOut n k Q y0 ∧
      ((resid (resid P k + resid Q k) k).card : ℤ) + 1 = (resid P k).card + (resid Q k).card ∧
      (∀ x ∈ P, ∀ y ∈ Q, (x + y) % k = (x0 + y0) % k → x % k = x0 % k ∧ y % k = y0 % k) := by
  classical
  set S := resid (P + Q) n with hSdef
  have hSb : ∀ s ∈ S, 0 ≤ s ∧ s < n := fun s hs => resid_bd hn hs
  have hSI : S ⊆ Ico 0 n := fun s hs => mem_Ico.2 (hSb s hs)
  obtain ⟨z, hzI, hzS⟩ := exists_mem_notMem_of_card_lt_card (s := S) (t := Ico 0 n) (by
    rw [Int.card_Ico]; omega)
  obtain ⟨hz0, hz1⟩ := mem_Ico.1 hzI
  have hSeq : S = (Ico 0 n).erase z := by
    refine eq_of_subset_of_card_le (fun s hs => mem_erase.2 ⟨fun h => hzS (h ▸ hs), hSI hs⟩) ?_
    rw [card_erase_of_mem hzI, Int.card_Ico]; omega
  have hSmem : ∀ t, 0 ≤ t → t < n → t ≠ z → t ∈ S := fun t h0 h1 hne => by
    rw [hSeq]; exact mem_erase.2 ⟨hne, mem_Ico.2 ⟨h0, h1⟩⟩
  have hsumS : ∀ p ∈ P, ∀ q ∈ Q, (p + q) % n ∈ S := fun p hp q hq =>
    mem_resid.2 ⟨p + q, add_mem_add hp hq, rfl⟩
  have hinjz : Set.InjOn (fun p => (z - p) % n) (P : Set ℤ) := by
    intro a ha b hb e
    have e' : z - a ≡ z - b [ZMOD n] := e
    have := e'.sub_left z
    simp only [sub_sub_cancel] at this
    have ha' := hP a ha; have hb' := hP b hb
    rwa [Int.ModEq, Int.emod_eq_of_lt ha'.1 ha'.2, Int.emod_eq_of_lt hb'.1 hb'.2] at this
  have hQeq : Q = (Ico 0 n) \ P.image (fun p => (z - p) % n) := by
    refine eq_of_subset_of_card_le (fun q hq => mem_sdiff.2 ⟨mem_Ico.2 (hQ q hq), fun himg => ?_⟩) ?_
    · obtain ⟨p, hp, e⟩ := mem_image.1 himg
      apply hzS
      have := hsumS p hp q hq
      rwa [← e, Int.add_emod_emod, add_sub_cancel, Int.emod_eq_of_lt hz0 hz1] at this
    · rw [card_sdiff_of_subset (fun t ht => by
        obtain ⟨p, -, rfl⟩ := mem_image.1 ht
        exact mem_Ico.2 ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩),
        card_image_of_injOn hinjz, Int.card_Ico]
      omega
  set g := (z - (x0 + y0)) % n with hgdef
  have hg0 : 0 ≤ g := Int.emod_nonneg _ hn.ne'
  have hgn : g < n := Int.emod_lt_of_pos _ hn
  have hgpos : 0 < g := by
    rcases eq_or_lt_of_le hg0 with h | h
    · exfalso
      have hcz : (x0 + y0) % n = z := by
        have := Int.emod_emod_of_dvd (z - (x0 + y0)) (dvd_refl n)
        have h2 : n ∣ z - (x0 + y0) := Int.dvd_of_emod_eq_zero h.symm
        rw [← Int.emod_eq_of_lt hz0 hz1]
        exact (Int.ModEq.eq (Int.modEq_of_dvd h2))
      exact hzS (hcz ▸ hsumS x0 hx0 y0 hy0)
    · exact h
  have hkey : ∀ p ∈ P, (p + g) % n ∉ P → p = x0 := by
    intro p hp hpg
    have hyQ : ((x0 + y0) - p) % n ∈ Q := by
      rw [hQeq, mem_sdiff]
      refine ⟨mem_Ico.2 ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩, fun himg => ?_⟩
      obtain ⟨p', hp', e⟩ := mem_image.1 himg
      apply hpg
      have hp'b := hP p' hp'
      have d1 := (show z - p' ≡ (x0 + y0) - p [ZMOD n] from e).dvd
      have d2 := dvd_sub_emod n (z - (x0 + y0))
      have : (p + g) % n = p' := by
        rw [hgdef]
        apply (Int.ModEq.eq _).trans (Int.emod_eq_of_lt hp'b.1 hp'b.2)
        apply Int.modEq_of_dvd
        have : p' - (p + (z - (x0 + y0)) % n) = ((x0 + y0) - p - (z - p')) + (z - (x0 + y0) - (z - (x0 + y0)) % n) := by ring
        rw [this]; exact dvd_add d1 d2
      rw [this]; exact hp'
    exact (hu p hp _ hyQ (by rw [Int.add_emod_emod]; congr 1; ring)).1
  have hwP : (z - y0) % n ∉ P := by
    intro hw
    apply hzS
    have := hsumS _ hw y0 hy0
    rwa [Int.emod_add_emod, sub_add_cancel, Int.emod_eq_of_lt hz0 hz1] at this
  have hPQ : (P.card : ℤ) + Q.card = n := by linarith
  by_cases hk1 : Int.gcd n g = 1
  · left
    have hg' : Int.gcd n (-g) = 1 := by rw [Int.gcd_neg]; exact hk1
    obtain ⟨J, hJn, hPJ⟩ := ap_of_key hn hP hx0 hg' hkey (Int.emod_nonneg _ hn.ne')
      (Int.emod_lt_of_pos _ hn) hwP
    have hPc : P.card = J := by rw [hPJ]; exact card_ap hg' hJn
    refine ⟨x0, z - x0 + (n - 1) * g, -g, by rw [hPc]; exact hPJ, q_ap hn hg' hJn hPJ hQeq hPQ, ?_⟩
    rw [Int.gcd_comm, hg', Nat.cast_one, Int.ediv_one]
    push_cast; linarith
  · right
    set k : ℤ := (Int.gcd n g : ℤ) with hkdef
    have hkn : k ∣ n := Int.gcd_dvd_left n g
    have hkg : k ∣ g := Int.gcd_dvd_right n g
    have hk0 : 0 < k := by
      have : Int.gcd n g ≠ 0 := by
        intro h0; rw [Int.gcd_eq_zero_iff] at h0; omega
      positivity
    have hk2 : 2 ≤ k := by
      have : (Int.gcd n g : ℤ) ≠ 1 := by exact_mod_cast hk1
      omega
    have hkltn : k < n := lt_of_le_of_lt (Int.le_of_dvd hgpos hkg) hgn
    have hbez : k = n * Int.gcdA n g + g * Int.gcdB n g := Int.gcd_eq_gcd_ab n g
    have hfP := fullOut_of_key hn hP hk0 hkg hkn hbez hkey
    have hzc : k ∣ z - (x0 + y0) := by
      have := dvd_sub_emod n (z - (x0 + y0))
      have h2 : k ∣ (z - (x0 + y0)) - (z - (x0 + y0)) % n := dvd_trans hkn this
      have := dvd_add h2 hkg
      simpa [hgdef] using this
    have hfQ : FullOut n k Q y0 := by
      intro q hq hqe q' h0 h1 e
      rw [hQeq, mem_sdiff]
      refine ⟨mem_Ico.2 ⟨h0, h1⟩, fun himg => ?_⟩
      obtain ⟨p, hp, ep⟩ := mem_image.1 himg
      have hpe : p % k ≠ x0 % k := by
        intro hpx
        apply hqe
        apply Int.ModEq.eq; apply Int.modEq_of_dvd
        have d1 := (show p ≡ x0 [ZMOD k] from hpx).dvd
        have d2 : k ∣ q' - (z - p) := by
          have := dvd_sub_emod n (z - p)
          rw [ep] at this
          exact dvd_trans hkn (by rw [show q' - (z - p) = -(z - p - q') by ring]; exact dvd_neg.2 this)
        have d3 := (show q' ≡ q [ZMOD k] from e).dvd
        rw [show y0 - q = -((z - (x0 + y0)) + (q' - (z - p)) + (q - q') + (x0 - p)) by ring]
        exact dvd_neg.2 (dvd_add (dvd_add (dvd_add hzc d2) d3) d1)
      have hmem := shift_mem hk0 hkn hn hfP hp hpe (z := z - q) (by
        apply Int.ModEq.eq; apply Int.modEq_of_dvd
        have d2 : k ∣ q' - (z - p) := by
          have := dvd_sub_emod n (z - p)
          rw [ep] at this
          exact dvd_trans hkn (by rw [show q' - (z - p) = -(z - p - q') by ring]; exact dvd_neg.2 this)
        have d3 := (show q' ≡ q [ZMOD k] from e).dvd
        rw [show p - (z - q) = (q' - (z - p)) + (q - q') by ring]
        exact dvd_add d2 d3)
      have : q ∈ P.image (fun p => (z - p) % n) :=
        mem_image.2 ⟨_, hmem, by
          rw [Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl n), ← Int.sub_emod, sub_sub_cancel,
            Int.emod_eq_of_lt (hQ q hq).1 (hQ q hq).2]⟩
      rw [hQeq] at hq
      exact (mem_sdiff.1 hq).2 this
    have hap : Aper n S := by
      intro g' hg'0 hg'n
      refine ⟨(z - g') % n, hSmem _ (Int.emod_nonneg _ hn.ne') (Int.emod_lt_of_pos _ hn) ?_, ?_⟩
      · intro h
        have : n ∣ g' := by
          have := (show z - g' ≡ z [ZMOD n] by
            rw [Int.ModEq, h, Int.emod_eq_of_lt hz0 hz1]).dvd
          simpa using this
        have := Int.le_of_dvd hg'0 this; omega
      · rw [Int.emod_add_emod, sub_add_cancel, Int.emod_eq_of_lt hz0 hz1]; exact hzS
    exact ⟨k, hk2, hkltn, hkn, hfP, hfQ,
      qs_crit hk0 hkltn hkn hn hP hQ hx0 hy0 hfP hfQ hap hcr,
      qs_uniq hk0 hkltn hkn hn hfP hfQ hap⟩

end BridgePlan.Cited
