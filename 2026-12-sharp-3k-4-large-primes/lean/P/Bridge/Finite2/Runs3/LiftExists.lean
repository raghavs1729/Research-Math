import P.Bridge.Finite2.Runs3.Lift

/-!
# Existence of periodic run lifts

`exists_runLift`: a nonempty `U ⊆ ZMod p` missing a point `c` has a `RunLift U (runs U 1)`, and
`runs U 1 ≥ 1`. The lift is read off the integer window `[c + 1, c + p - 1]` (`interleave`).
-/

open Finset

namespace BridgePlan.Finite2

open LowDensity

variable {p : ℕ} [Fact p.Prime]

theorem cast_eq_iff_of_window {a n m : ℤ} (hn : a ≤ n ∧ n < a + p) (hm : a ≤ m ∧ m < a + p)
    (e : (n : ZMod p) = (m : ZMod p)) : n = m := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have : c = 0 := by
    by_contra hc0
    rcases lt_or_gt_of_ne hc0 with h | h
    · nlinarith
    · nlinarith
  subst this; omega

/-- The representative of `x` in `[a, a + p)`. -/
theorem exists_rep (a : ℤ) (x : ZMod p) : ∃ n : ℤ, a ≤ n ∧ n < a + p ∧ (n : ZMod p) = x := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := Int.emod_nonneg ((x.val : ℤ) - a) hp0.ne'
  have h2 := Int.emod_lt_of_pos ((x.val : ℤ) - a) hp0
  refine ⟨a + ((x.val : ℤ) - a) % p, by omega, by omega, ?_⟩
  rw [Int.cast_add, ZMod.intCast_mod, Int.cast_sub]; simp

theorem idx_lt {k : ℕ} (hk : 0 < k) (i : ℤ) : (i % (k : ℤ)).toNat < k := by
  have := Int.emod_lt_of_pos i (show (0 : ℤ) < k by exact_mod_cast hk)
  have := Int.emod_nonneg i (show (k : ℤ) ≠ 0 by exact_mod_cast hk.ne')
  omega

/-- Index modulo `k`. -/
def idx {k : ℕ} (hk : 0 < k) (i : ℤ) : Fin k := ⟨(i % (k : ℤ)).toNat, idx_lt hk i⟩

theorem idx_val {k : ℕ} (hk : 0 < k) (i : ℤ) : ((idx hk i : ℕ) : ℤ) = i % k := by
  have := Int.emod_nonneg i (show (k : ℤ) ≠ 0 by exact_mod_cast hk.ne')
  simp [idx, Int.toNat_of_nonneg this]

theorem idx_add_k {k : ℕ} (hk : 0 < k) (i : ℤ) : idx hk (i + k) = idx hk i := by
  apply Fin.ext; simp [idx, Int.add_emod_right]

theorem div_add_k {k : ℕ} (hk : 0 < k) (i : ℤ) : (i + k) / (k : ℤ) = i / k + 1 := by
  have := Int.add_mul_ediv_right i 1 (show (k : ℤ) ≠ 0 by exact_mod_cast hk.ne')
  simpa using this

theorem idx_add_mul {k : ℕ} (hk : 0 < k) (j : Fin k) (q : ℤ) :
    idx hk ((j : ℤ) + k * q) = j ∧ ((j : ℤ) + k * q) / (k : ℤ) = q := by
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have h := (Int.ediv_emod_unique (a := (j : ℤ) + k * q) (r := (j : ℤ)) (q := q) hk').2
    ⟨by ring, by positivity, by exact_mod_cast j.2⟩
  refine ⟨Fin.ext ?_, h.1⟩
  simp [idx, h.2]

theorem exists_runLift (U : Finset (ZMod p)) (hne : U.Nonempty) (c : ZMod p) (hc : c ∉ U) :
    0 < runs U 1 ∧ Nonempty (RunLift U (runs U 1)) := by
  classical
  have hp0 : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  set c' : ℤ := (c.val : ℤ)
  have hcc : ((c' : ℤ) : ZMod p) = c := by simp [c']
  set V := (Icc (c' + 1) (c' + p - 1)).filter (fun n : ℤ => (n : ZMod p) ∈ U) with hVdef
  have hwin : ∀ n, c' ≤ n → n ≤ c' + p → (n ∈ V ↔ (n : ZMod p) ∈ U) := by
    intro n h0 h1
    rcases eq_or_lt_of_le h0 with h | h
    · subst h; simp only [hVdef, mem_filter, mem_Icc]; rw [hcc]; simp [hc]
    rcases eq_or_lt_of_le h1 with h' | h'
    · subst h'
      simp only [hVdef, mem_filter, mem_Icc]
      rw [show ((c' + p : ℤ) : ZMod p) = c by simp [hcc]]; simp [hc]
    · simp only [hVdef, mem_filter, mem_Icc]
      constructor
      · exact fun h => h.2
      · exact fun h2 => ⟨⟨by omega, by omega⟩, h2⟩
  have hVw : ∀ n ∈ V, c' + 1 ≤ n ∧ n ≤ c' + p - 1 := fun n hn => mem_Icc.1 (mem_filter.1 hn).1
  -- number of starts
  have hk : (zst V).card = runs U 1 := by
    unfold runs
    refine card_bij (fun n _ => (n : ZMod p)) ?_ ?_ ?_
    · intro n hn
      obtain ⟨hnV, hn1⟩ := mem_filter.1 hn
      have hw := hVw n hnV
      refine mem_filter.2 ⟨(hwin n (by omega) (by omega)).1 hnV, ?_⟩
      have := (hwin (n - 1) (by omega) (by omega)).not.1 hn1
      simpa using this
    · intro n hn m hm e
      have hn' := hVw n (mem_filter.1 hn).1
      have hm' := hVw m (mem_filter.1 hm).1
      exact cast_eq_iff_of_window (a := c' + 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ e
    · intro x hx
      obtain ⟨hxU, hx1⟩ := mem_filter.1 hx
      obtain ⟨n, h0, h1, rfl⟩ := exists_rep (p := p) (c' + 1) x
      have hne' : n ≠ c' + p := by
        rintro rfl; apply hc; rw [show ((c' + p : ℤ) : ZMod p) = c by simp [hcc]] at hxU; exact hxU
      refine ⟨n, mem_filter.2 ⟨(hwin n (by omega) (by omega)).2 hxU, ?_⟩, rfl⟩
      rw [hwin (n - 1) (by omega) (by omega)]
      simpa using hx1
  set k := runs U 1
  -- `k > 0`
  obtain ⟨u, hu⟩ := hne
  obtain ⟨n0, h0, h1, hn0⟩ := exists_rep (p := p) (c' + 1) u
  have hn0V : n0 ∈ V := by
    have hne' : n0 ≠ c' + p := by
      rintro rfl; apply hc; rw [show ((c' + p : ℤ) : ZMod p) = c by simp [hcc]] at hn0
      rw [hn0]; exact hu
    exact (hwin n0 (by omega) (by omega)).2 (hn0 ▸ hu)
  have hkpos : 0 < k := by
    rw [← hk]; exact card_pos.2 ⟨_, runStart_mem_zst hn0V⟩
  refine ⟨hkpos, ?_⟩
  obtain ⟨-, hle, hlt, hmem⟩ := interleave V hk
  set s := (zst V).orderEmbOfFin hk
  set e := (zen V).orderEmbOfFin ((card_zst_eq_zen V).symm.trans hk)
  have hsw : ∀ j, c' + 1 ≤ s j ∧ s j ≤ c' + p - 1 := fun j =>
    hVw _ (mem_filter.1 (orderEmbOfFin_mem (zst V) hk j)).1
  have hew : ∀ j, c' + 1 ≤ e j ∧ e j ≤ c' + p - 1 := fun j =>
    hVw _ (mem_filter.1 (orderEmbOfFin_mem (zen V) _ j)).1
  have hK : (0 : ℤ) < k := by exact_mod_cast hkpos
  refine ⟨{
    S := fun i => s (idx hkpos i) + p * (i / k)
    L := fun i => e (idx hkpos i) - s (idx hkpos i) + 1
    perS := fun i => by rw [idx_add_k, div_add_k hkpos]; ring
    perL := fun i => by simp only [idx_add_k]
    pos := fun i => by have := hle (idx hkpos i); omega
    gap := fun i => ?_
    mem := fun n => ?_ }⟩
  · -- gap
    have hr0 := Int.emod_nonneg i hK.ne'
    have hr1 := Int.emod_lt_of_pos i hK
    have hdecomp := Int.emod_add_ediv_mul i (k : ℤ)
    by_cases hr : i % k + 1 < k
    · set j : Fin k := ⟨(i % (k : ℤ)).toNat + 1, by omega⟩
      have h1 : idx hkpos i = ⟨(i % (k : ℤ)).toNat, idx_lt hkpos i⟩ := rfl
      have h2 := idx_add_mul hkpos j (i / k)
      have e2 : (j : ℤ) + k * (i / k) = i + 1 := by
        simp only [j]; push_cast; rw [Int.toNat_of_nonneg hr0]; linarith
      rw [e2] at h2
      rw [h2.1, h2.2]
      have := hlt (idx hkpos i) j (by rw [h1]; simp only [j, Fin.mk_lt_mk]; omega)
      linarith
    · have hr' : i % k = k - 1 := by omega
      have h2 := idx_add_mul hkpos ⟨0, hkpos⟩ (i / k + 1)
      have e2 : ((⟨0, hkpos⟩ : Fin k) : ℤ) + k * (i / k + 1) = i + 1 := by
        simp only [Nat.cast_zero, zero_add]; linarith
      rw [e2] at h2
      rw [h2.1, h2.2]
      have := (hew (idx hkpos i)).2
      have := (hsw ⟨0, hkpos⟩).1
      nlinarith
  · -- membership
    constructor
    · intro hn
      set q := (n - c' - 1) / p
      have hq0 := Int.emod_nonneg (n - c' - 1) hp0.ne'
      have hq1 := Int.emod_lt_of_pos (n - c' - 1) hp0
      have hqd := Int.emod_add_ediv_mul (n - c' - 1) p
      have hc1 : ((n - p * q : ℤ) : ZMod p) = (n : ZMod p) := by simp
      have hn' : n - p * q ≠ c' + p := by
        intro h; apply hc
        have : ((n - p * q : ℤ) : ZMod p) = c := by rw [h]; simp [hcc]
        rw [← this, hc1]; exact hn
      have hnV : n - p * q ∈ V :=
        (hwin _ (by linarith) (by linarith)).2 (hc1 ▸ hn)
      obtain ⟨j, hj1, hj2⟩ := (hmem _).1 hnV
      have h2 := idx_add_mul hkpos j q
      refine ⟨(j : ℤ) + k * q, ?_, ?_⟩ <;> rw [h2.1, h2.2] <;> linarith
    · rintro ⟨i, h1, h2⟩
      have hnV : n - p * (i / k) ∈ V := (hmem _).2 ⟨idx hkpos i, by linarith, by linarith⟩
      have hw := hVw _ hnV
      have := (hwin _ (by omega) (by omega)).1 hnV
      simpa using this

end BridgePlan.Finite2
