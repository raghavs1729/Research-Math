import P.Bridge.HalfA.Dense

-- ===== Coincide =====

/-!
# Two sides coincide; the corrections exclude it (DENSEFOUR l.55, HIGHSPARSE l.42–65)

`sides_equal_gen`: with equal diameters, zero slacks `σ, d` at both sides `i+1, i+2`, equal low parts
after `q` and equal high tips, the lifted sides `i+1`, `i+2` are equal.
`corrections_contra`: equal lifted sides `i+1, i+2` of sizes `r+3`, or `r+4` with side `i` of size
`r+3`, contradict the corrections of the admissibility condition.
-/

open Finset

namespace BridgePlan.HalfA

open LowDensity

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

theorem sides_equal_gen (hN : c.Cut N) (i : Fin 3) (hL : c.L (i + 1) = c.L (i + 2))
    (hs1 : c.sig (i + 1) = 0) (hs2 : c.sig (i + 2) = 0) (hd1 : c.dd N (i + 1) = 0)
    (hd2 : c.dd N (i + 2) = 0)
    (hlow : ∀ x, c.qp ≤ x → x ≤ N - c.m (i + 1) → (x ∈ c.S (i + 1) ↔ x ∈ c.S (i + 2)))
    (hhigh : c.defic (i + 1) 0 N = c.defic (i + 2) 0 N) : c.S (i + 1) = c.S (i + 2) := by
  have hm : c.m (i + 1) = c.m (i + 2) := by unfold m; rw [hL]
  have e11 := fin3_11 i; have e12 := fin3_12 i; have e21 := fin3_21 i; have e22 := fin3_22 i
  have hLi := hN.hL (i + 1)
  have hQ := hN.hQ
  have hq' : c.q' = c.L i + c.L (i + 1) + c.L (i + 2) - p - c.q := by
    unfold q' P; fin_cases i <;> simp <;> ring
  have hmem : ∀ j, ∀ x, c.L j - N ≤ x → x ≤ c.L j → (x ∈ c.S j ↔ c.L j - x ∈ c.defic j 0 N) := by
    intro j x h1 h2
    simp only [defic, mem_filter, mem_image]
    constructor
    · intro hx; exact ⟨⟨x, hx, rfl⟩, by omega, by omega⟩
    · rintro ⟨⟨y, hy, hyx⟩, -⟩; rwa [show x = y by omega]
  ext x
  by_cases hxr : x < 0 ∨ c.L (i + 1) < x
  · constructor
    · intro hx; have := c.sub _ x hx; omega
    · intro hx; have := c.sub _ x hx; omega
  push Not at hxr
  obtain ⟨hx0, hxL⟩ := hxr
  by_cases hxq : x ≤ c.q
  · have hq0 : 0 ≤ c.q := le_trans hx0 hxq
    have k2 := sig_zero_iff hq0 (i + 2) hs2 (c.q - x) (by omega) (by omega)
    have k1 := sig_zero_iff hq0 (i + 1) hs1 x hx0 hxq
    rw [e21, e22] at k2; rw [e11, e12] at k1
    rw [show c.q - (c.q - x) = x by ring] at k2
    rw [k1]; constructor
    · intro h1 h2; exact (k2.1 h2) h1
    · intro h1; by_contra h2; exact h1 ((k2.2 h2))
  · push Not at hxq
    have hqp : c.qp ≤ x := by unfold qp; omega
    by_cases hxlow : x ≤ N - c.m (i + 1)
    · exact hlow x hqp hxlow
    · push Not at hxlow
      by_cases hxhi : c.L (i + 1) - N ≤ x
      · rw [hmem (i + 1) x hxhi hxL, hmem (i + 2) x (by rw [← hL]; exact hxhi) (by rw [← hL]; exact hxL),
          hhigh, hL]
      · push Not at hxhi
        have hxI1 : x ∈ c.Imid N (i + 1) := by simp only [Imid, mem_Icc]; constructor <;> omega
        have hxI2 : x ∈ c.Imid N (i + 2) := by
          simp only [Imid, mem_Icc]; rw [← hm, ← hL]; constructor <;> omega
        set y := p + c.q - c.L (i + 2) - x
        have hmi : c.m i = c.q' - c.L i := rfl
        have hm1 : c.m (i + 1) = c.q' - c.L (i + 1) := rfl
        have hyI : y ∈ c.Imid N i := by
          simp only [Imid, mem_Icc] at hxI1 ⊢; rw [hmi]; rw [hm1] at hxI1; constructor <;> omega
        have k1 := dd_zero_iff hN (i + 1) hd1 x (by rw [e11]; exact hxI2)
        have k2 := dd_zero_iff hN (i + 2) hd2 y (by rw [e21]; exact hyI)
        rw [e11, e12] at k1; rw [e21, e22] at k2
        rw [show p + c.q - c.L (i + 2) - y = x by simp only [y]; ring] at k2
        rw [k1, hL]
        constructor
        · intro hx hy; exact (k2.1 hy) hx
        · intro hy; by_contra hx; exact hy (k2.2 hx)

end LiftCfg

/-- Equal lifted sides `i+1, i+2` of size `r+3`, or of size `r+4` with side `i` of size `r+3`, are
excluded by the corrections (G (8)). -/
theorem corrections_contra {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)} (hE : Extremal A B C)
    (c : LiftCfg p) (hc : c.IsLiftOf (side A B C)) (hr : 2 ≤ trioR A B C) (i : Fin 3)
    (hsame : c.S (i + 1) = c.S (i + 2))
    (he : (c.ee (i + 1) = 0 ∧ c.ee (i + 2) = 0) ∨ (c.ee i = 0 ∧ c.ee (i + 1) = 1 ∧ c.ee (i + 2) = 1)) :
    False := by
  have hrr := c.r_of_lift hc
  have hcard : ∀ j, ((side A B C j).card : ℤ) = c.sz j := fun j => by rw [c.card_of_lift hc j]; rfl
  obtain ⟨d, hd, t, hX, -⟩ := hc
  have htr : IsTranslate (side A B C (i + 1)) (side A B C (i + 2)) := by
    refine ⟨t (i + 1) - t (i + 2), ?_⟩
    rw [hX (i + 1), hX (i + 2), hsame, image_image]
    congr 1; funext z; simp only [Function.comp]; ring
  have hadm := hE.bad.1
  rcases he with ⟨e1, e2⟩ | ⟨e0, e1, e2⟩
  · have hs := side_ge hadm (i + 1)
    have hdel : delta (trioR A B C) (side A B C (i + 1)) (side A B C (i + 1 + 1))
        (side A B C (i + 1 + 2)) = 1 := by
      unfold delta; split_ifs with hcond
      · rfl
      · exfalso; apply hcond; left; refine ⟨by omega, Or.inl ?_⟩
        rw [LiftCfg.fin3_11]; exact htr
    rw [hdel, hcard] at hs; unfold LiftCfg.ee at e1; omega
  · have hs := side_ge hadm i
    have hdel : delta (trioR A B C) (side A B C i) (side A B C (i + 1)) (side A B C (i + 2)) = 1 := by
      unfold delta; split_ifs with hcond
      · rfl
      · exfalso; apply hcond; right
        refine ⟨by omega, htr, ?_, ?_⟩
        · rw [hcard]; unfold LiftCfg.ee at e1; omega
        · rw [hcard]; unfold LiftCfg.ee at e2; omega
    rw [hdel, hcard] at hs; unfold LiftCfg.ee at e0; omega

end BridgePlan.HalfA

-- ===== SparseCut =====

/-!
# HIGHSPARSE, exact cut: slack identities (HIGHSPARSE l.13–30)

Cut `N` (`Cut`) through which every upper deficit is `≤ N/2` ("exact cut") and a multiple of `d ≥ 2`.
`F_i = H_{i+1} + H_{i+2}` (truncated high sums), `f_i = h_{i+1} + h_{i+2} − 1 + θ_i` (`θ_i ≥ 0`),
`w_i = ⌊D*_i/2⌋ + 1 + P⁺_i − f_i ≥ 0` with `D*_i = D_i + a`, `o_i = D*_i mod 2`,
`β_i = e_i + d_{i+1} + d_{i+2}`, and the per-side identity
`3h_i − U + 1 − a + P⁺_i − ΣP⁺ − σ_{i+1} − σ_{i+2} = β_i + 2θ_i + 2w_i + o_i`,
whose sum is (3): `Σ(β + 2θ + 2w + o) + 2ΣP⁺ + 2Σσ + 3a = 3`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

/-- Exact sparse cut: all deficits through `N` are at most `N/2`. -/
def Sparse (c : LiftCfg p) (N : ℤ) : Prop := ∀ i, ∀ v ∈ c.defic i 0 N, 2 * v ≤ N

def Fs (c : LiftCfg p) (N : ℤ) (i : Fin 3) : Finset ℤ := c.defic (i + 1) 0 N + c.defic (i + 2) 0 N
def hc (c : LiftCfg p) (N : ℤ) (i : Fin 3) : ℤ := (c.defic i 0 N).card
def th (c : LiftCfg p) (N : ℤ) (i : Fin 3) : ℤ := (c.Fs N i).card - c.hc N (i + 1) - c.hc N (i + 2) + 1
def ws (c : LiftCfg p) (N : ℤ) (i : Fin 3) : ℤ := (c.D i + c.aa) / 2 + 1 + c.Pp N i - (c.Fs N i).card
def os (c : LiftCfg p) (i : Fin 3) : ℤ := (c.D i + c.aa) % 2
def bt (c : LiftCfg p) (N : ℤ) (i : Fin 3) : ℤ := c.ee i + c.dd N (i + 1) + c.dd N (i + 2)

theorem th_nonneg (hN : c.Cut N) (i : Fin 3) : 0 ≤ c.th N i := by
  have h1 := cauchy_davenport_add_of_linearOrder_isCancelAdd
    (s := c.defic (i + 1) 0 N) (t := c.defic (i + 2) 0 N) ⟨0, zero_mem_defic hN _⟩ ⟨0, zero_mem_defic hN _⟩
  have h2 : 1 ≤ (c.defic (i + 1) 0 N).card := card_pos.2 ⟨0, zero_mem_defic hN _⟩
  unfold th hc Fs; omega

theorem ws_nonneg (hN : c.Cut N) (hsp : c.Sparse N) {d : ℤ} (hd : 2 ≤ d) (hdiv : c.DivCut N d)
    (i : Fin 3) : 0 ≤ c.ws N i := by
  classical
  have hd0 : 0 < d := by omega
  have hDa : 0 ≤ c.D i + c.aa := by have := hN.hDnn i; have := aa_nonneg (c := c); omega
  have hmq := m_add_qp (c := c) i
  have hD := c.D_eq i
  have hmi : c.m i = c.q' - c.L i := rfl
  have hq' : c.q' = c.L i + c.L (i + 1) + c.L (i + 2) - p - c.q := by
    unfold q' P; fin_cases i <;> simp <;> ring
  -- low part: multiples of `d` in `[0, D*]`
  have k1 : ((c.Fs N i).filter (· ≤ c.D i + c.aa)).card ≤ (Icc 0 ((c.D i + c.aa) / d)).card := by
    apply card_le_card_of_injOn (fun s => s / d)
    · intro s hs
      simp only [coe_filter, Fs, Set.mem_ofPred_eq] at hs
      obtain ⟨⟨a, ha, b, hb, rfl⟩, hle⟩ := And.intro (mem_add.1 hs.1) hs.2
      have := (mem_filter.1 ha).2; have := (mem_filter.1 hb).2
      simp only [coe_Icc, Set.mem_Icc]
      exact ⟨Int.ediv_nonneg (by omega) hd0.le, Int.ediv_le_ediv hd0 hle⟩
    · intro s hs s' hs' h
      simp only [coe_filter, Fs, Set.mem_ofPred_eq] at hs hs'
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs.1
      obtain ⟨a', ha', b', hb', rfl⟩ := mem_add.1 hs'.1
      obtain ⟨k1, hk1⟩ := hdiv _ a ha; obtain ⟨k2, hk2⟩ := hdiv _ b hb
      obtain ⟨k3, hk3⟩ := hdiv _ a' ha'; obtain ⟨k4, hk4⟩ := hdiv _ b' hb'
      simp only at h
      rw [hk1, hk2, hk3, hk4, ← mul_add, ← mul_add, Int.mul_ediv_cancel_left _ hd0.ne',
        Int.mul_ediv_cancel_left _ hd0.ne'] at h
      rw [hk1, hk2, hk3, hk4, ← mul_add, ← mul_add, h]
  have k1' : ((Icc 0 ((c.D i + c.aa) / d)).card : ℤ) ≤ (c.D i + c.aa) / 2 + 1 := by
    rw [Int.card_Icc]
    have h0 : 0 ≤ (c.D i + c.aa) / d := Int.ediv_nonneg hDa hd0.le
    have hm : (c.D i + c.aa) / d * d ≤ c.D i + c.aa := Int.ediv_mul_le _ hd0.ne'
    have : (c.D i + c.aa) / d ≤ (c.D i + c.aa) / 2 :=
      (Int.le_ediv_iff_mul_le (by norm_num)).2 (by nlinarith)
    omega
  -- high part: holes after `q`
  have k2 : ((c.Fs N i).filter (fun s => ¬ s ≤ c.D i + c.aa)).card ≤
      ((Icc c.qp (N - c.m i)).filter (· ∉ c.S i)).card := by
    apply card_le_card_of_injOn (fun s => s - c.m i)
    · intro s hs
      simp only [coe_filter, Fs, Set.mem_ofPred_eq] at hs
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs.1
      have ha2 := hsp _ a ha; have hb2 := hsp _ b hb
      simp only [defic, mem_filter, mem_image] at ha hb
      obtain ⟨⟨y, hy, rfl⟩, -⟩ := ha
      obtain ⟨⟨z, hz, rfl⟩, -⟩ := hb
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq]
      refine ⟨⟨by omega, by omega⟩, fun hx => ?_⟩
      exact c.avoid' i hx hy hz (by rw [show c.L (i + 1) - y + (c.L (i + 2) - z) - c.m i + y + z - c.q = p by omega])
    · intro a _ b _ h; simp only at h; omega
  have s1 := card_filter_add_card_filter_not (s := c.Fs N i) (· ≤ c.D i + c.aa)
  unfold ws Pp holes
  push_cast at k1 k2
  omega

/-- Per-side identity of HIGHSPARSE (from (1) and (2) of the source). -/
theorem sparse_identity (hN : c.Cut N) (i : Fin 3) :
    3 * c.hc N i - (c.hc N 0 + c.hc N 1 + c.hc N 2) + 1 - c.aa + c.Pp N i -
      (c.Pp N 0 + c.Pp N 1 + c.Pp N 2) - c.sig (i + 1) - c.sig (i + 2) =
      c.bt N i + 2 * c.th N i + 2 * c.ws N i + c.os i := by
  have hD := D_from_E (c := c) i
  have e1 := cut_identity hN (i + 1)
  have e2 := cut_identity hN (i + 2)
  rw [fin3_11, fin3_12] at e1
  rw [fin3_21, fin3_22] at e2
  have hdo : c.D i + c.aa = 2 * ((c.D i + c.aa) / 2) + (c.D i + c.aa) % 2 :=
    (Int.mul_ediv_add_emod _ _).symm
  have hsum : ∀ f : Fin 3 → ℤ, f 0 + f 1 + f 2 = f i + f (i + 1) + f (i + 2) := by
    intro f; fin_cases i <;> simp <;> ring
  rw [hsum (c.hc N), hsum (c.Pp N)]
  unfold bt th ws os hc gg at *
  linarith

/-- The total budget (3) of HIGHSPARSE. -/
theorem sparse_total (hN : c.Cut N) :
    (c.bt N 0 + 2 * c.th N 0 + 2 * c.ws N 0 + c.os 0) + (c.bt N 1 + 2 * c.th N 1 + 2 * c.ws N 1 + c.os 1) +
      (c.bt N 2 + 2 * c.th N 2 + 2 * c.ws N 2 + c.os 2) +
      2 * (c.Pp N 0 + c.Pp N 1 + c.Pp N 2) + 2 * (c.sig 0 + c.sig 1 + c.sig 2) + 3 * c.aa = 3 := by
  have i0 := sparse_identity hN 0
  have i1 := sparse_identity hN 1
  have i2 := sparse_identity hN 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at i0 i1 i2
  linarith

end LiftCfg

end BridgePlan.HalfA

-- ===== SparseLemmas =====

/-!
# HIGHSPARSE, exact cut: auxiliary counts (HIGHSPARSE l.38–65)
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfA

/-- A set of multiples of `d ≥ 2` in `[0, M]` has at most `M/d + 1 ≤ M/2 + 1` elements. -/
theorem card_le_of_dvd (H : Finset ℤ) (M d : ℤ) (hd : 2 ≤ d) (hM : 0 ≤ M)
    (h : ∀ v ∈ H, 0 ≤ v ∧ v ≤ M ∧ d ∣ v) : (H.card : ℤ) ≤ M / d + 1 := by
  have hd0 : 0 < d := by omega
  have := card_le_card_of_injOn (s := H) (t := Icc 0 (M / d)) (fun v => v / d)
    (by intro v hv; have := h v hv
        simp only [coe_Icc, Set.mem_Icc]
        exact ⟨Int.ediv_nonneg this.1 hd0.le, Int.ediv_le_ediv hd0 this.2.1⟩)
    (by intro a ha b hb hab
        obtain ⟨ka, hka⟩ := (h a ha).2.2; obtain ⟨kb, hkb⟩ := (h b hb).2.2
        simp only at hab
        rw [hka, hkb, Int.mul_ediv_cancel_left _ hd0.ne', Int.mul_ediv_cancel_left _ hd0.ne'] at hab
        rw [hka, hkb, hab])
  rw [Int.card_Icc] at this
  have : 0 ≤ M / d := Int.ediv_nonneg hM hd0.le
  omega

theorem div_le_half (M d : ℤ) (hd : 2 ≤ d) (hM : 0 ≤ M) : M / d ≤ M / 2 := by
  have hd0 : 0 < d := by omega
  have h0 : 0 ≤ M / d := Int.ediv_nonneg hM hd0.le
  have hm : M / d * d ≤ M := Int.ediv_mul_le _ hd0.ne'
  exact (Int.le_ediv_iff_mul_le (by norm_num)).2 (by nlinarith)

/-- Even numbers in `[0, 2k − 2]`, `k` of them: a set of `k` such numbers is all of them. -/
theorem eq_evens (H : Finset ℤ) (k : ℤ) (hk : 1 ≤ k) (h : ∀ v ∈ H, 0 ≤ v ∧ v ≤ 2 * k - 2 ∧ 2 ∣ v)
    (hcard : (H.card : ℤ) = k) : H = (Icc 0 (k - 1)).image (fun j => 2 * j) := by
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨h0, h1, ⟨j, rfl⟩⟩ := h v hv
    exact mem_image.2 ⟨j, mem_Icc.2 ⟨by omega, by omega⟩, rfl⟩
  · rw [card_image_of_injective _ (fun a b hab => by simpa using hab), Int.card_Icc] at *
    omega

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

theorem defic_mem (_hN : c.Cut N) {i : Fin 3} {v : ℤ} (hv : v ∈ c.defic i 0 N) : 0 ≤ v ∧ v ≤ N := by
  simp only [defic, mem_filter] at hv; exact hv.2

theorem Fs_card_le_mul (i : Fin 3) : ((c.Fs N i).card : ℤ) ≤ c.hc N (i + 1) * c.hc N (i + 2) := by
  unfold Fs hc; exact_mod_cast card_add_le

/-- With no low holes after `q`, all high sums are `≤ D*`. -/
theorem Fs_le_of_Pp (hN : c.Cut N) (hsp : c.Sparse N) (i : Fin 3) (hP : c.Pp N i = 0) :
    ∀ s ∈ c.Fs N i, s ≤ c.D i + c.aa := by
  intro s hs
  by_contra hlt; push Not at hlt
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs
  have ha2 := hsp _ a ha; have hb2 := hsp _ b hb
  have hmq := m_add_qp (c := c) i
  have hD := c.D_eq i
  have hmi : c.m i = c.q' - c.L i := rfl
  have hq' : c.q' = c.L i + c.L (i + 1) + c.L (i + 2) - p - c.q := by
    unfold q' P; fin_cases i <;> simp <;> ring
  simp only [defic, mem_filter, mem_image] at ha hb
  obtain ⟨⟨y, hy, rfl⟩, -⟩ := ha
  obtain ⟨⟨z, hz, rfl⟩, -⟩ := hb
  have hx : c.L (i + 1) - y + (c.L (i + 2) - z) - c.m i ∈ (Icc c.qp (N - c.m i)).filter (· ∉ c.S i) := by
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨by omega, by omega⟩, fun hx => ?_⟩
    exact c.avoid' i hx hy hz (by rw [show c.L (i + 1) - y + (c.L (i + 2) - z) - c.m i + y + z - c.q = p by omega])
  have := card_pos.2 ⟨_, hx⟩
  unfold Pp holes at hP; omega

theorem Fs_card_le_div (hN : c.Cut N) (hsp : c.Sparse N) {d : ℤ} (hd : 2 ≤ d) (hdiv : c.DivCut N d)
    (i : Fin 3) (hP : c.Pp N i = 0) : ((c.Fs N i).card : ℤ) ≤ (c.D i + c.aa) / d + 1 := by
  have hDa : 0 ≤ c.D i + c.aa := by have := hN.hDnn i; have := aa_nonneg (c := c); omega
  apply card_le_of_dvd _ _ d hd hDa
  intro s hs
  refine ⟨?_, Fs_le_of_Pp hN hsp i hP s hs, ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs
    have := (defic_mem hN ha).1; have := (defic_mem hN hb).1; omega
  · obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hs
    exact dvd_add (hdiv _ a ha) (hdiv _ b hb)

theorem hc_pos (hN : c.Cut N) (i : Fin 3) : 1 ≤ c.hc N i := by
  unfold hc; exact_mod_cast card_pos.2 ⟨0, zero_mem_defic hN i⟩

/-- The maximal deficit of side `i` through the cut. -/
noncomputable def mx (hN : c.Cut N) (i : Fin 3) : ℤ := (c.defic i 0 N).max' ⟨0, zero_mem_defic hN i⟩

theorem mx_mem (hN : c.Cut N) (i : Fin 3) : c.mx hN i ∈ c.defic i 0 N := max'_mem _ _

theorem le_mx (hN : c.Cut N) (i : Fin 3) {v : ℤ} (hv : v ∈ c.defic i 0 N) : v ≤ c.mx hN i :=
  le_max' _ _ hv

/-- `h_i ≤ max/2 + 1`, i.e. `max ≥ 2h_i − 2`. -/
theorem mx_ge (hN : c.Cut N) {d : ℤ} (hd : 2 ≤ d) (hdiv : c.DivCut N d) (i : Fin 3) :
    2 * c.hc N i - 2 ≤ c.mx hN i := by
  have hM : 0 ≤ c.mx hN i := (defic_mem hN (mx_mem hN i)).1
  have := card_le_of_dvd (c.defic i 0 N) (c.mx hN i) d hd hM
    (fun v hv => ⟨(defic_mem hN hv).1, le_mx hN i hv, hdiv i v hv⟩)
  have := div_le_half (c.mx hN i) d hd hM
  unfold hc; omega

/-- The sum of the two maxima is a high sum. -/
theorem mx_add_mem (hN : c.Cut N) (i : Fin 3) : c.mx hN (i + 1) + c.mx hN (i + 2) ∈ c.Fs N i :=
  add_mem_add (mx_mem hN _) (mx_mem hN _)

/-- At `d = 2`, a side with `h_j` deficits and maximum `≤ 2h_j − 2` has exactly the evens. -/
theorem defic_evens (hN : c.Cut N) (hdiv : c.DivCut N 2) (j : Fin 3)
    (hmx : c.mx hN j ≤ 2 * c.hc N j - 2) :
    c.defic j 0 N = (Icc 0 (c.hc N j - 1)).image (fun t => 2 * t) :=
  eq_evens _ _ (hc_pos hN j) (fun v hv => ⟨(defic_mem hN hv).1, (le_mx hN j hv).trans hmx, hdiv j v hv⟩)
    rfl

/-- LASTHOLE: opposite a side of maximal size there are at least three high sums. -/
theorem Fs_ge_three (hN : c.Cut N) (i : Fin 3)
    (h3 : 3 ≤ ((c.S (i + 1) + c.S (i + 2)).filter (fun s => s + (p : ℤ) ∈ c.S (i + 1) + c.S (i + 2))).card) :
    3 ≤ (c.Fs N i).card := by
  classical
  have hDi := c.D_eq i
  have hDN := hN.hD i
  have ha := aa_nonneg (c := c)
  refine le_trans h3 (card_le_card_of_injOn (fun s => c.D i - s) ?_ ?_)
  · intro s hs
    simp only [coe_filter, Set.mem_ofPred_eq, Finset.mem_add] at hs
    obtain ⟨⟨y, hy, z, hz, rfl⟩, ⟨y', hy', z', hz', hyz⟩⟩ := hs
    have := c.sub _ y hy; have := c.sub _ z hz; have := c.sub _ y' hy'; have := c.sub _ z' hz'
    simp only [coe_add, Fs]
    refine Set.mem_add.2 ⟨c.L (i + 1) - y', ?_, c.L (i + 2) - z', ?_, by omega⟩
    · simp only [defic, coe_filter, mem_image, Set.mem_ofPred_eq]
      exact ⟨⟨y', hy', rfl⟩, by omega, by omega⟩
    · simp only [defic, coe_filter, mem_image, Set.mem_ofPred_eq]
      exact ⟨⟨z', hz', rfl⟩, by omega, by omega⟩
  · intro a _ b _ hab; simp only at hab; omega

end LiftCfg

end BridgePlan.HalfA

-- ===== SparseFinal =====

/-!
# HIGHSPARSE, exact cut (HIGHSPARSE l.38–65)

For a lifted extremal failure and an exact sparse cut `N` (`Cut`, every deficit through `N` at most
`N/2`) through which all deficits are multiples of a common `d ≥ 2`: contradiction. The budget (3)
leaves `a ≤ 1`; each case forces `d = 2`, the tips `{0, 2, …, 2h−2}` on two sides with equal diameters
and zero slacks, so two sides coincide, excluded by the corrections.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfA

open LowDensity

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

/-- The conclusion of the case analysis: sides `i+1, i+2` satisfy the hypotheses of
`sides_equal_gen` and one of the two size patterns. -/
def PairCond (c : LiftCfg p) (N : ℤ) (i : Fin 3) : Prop :=
  c.L (i + 1) = c.L (i + 2) ∧ c.sig (i + 1) = 0 ∧ c.sig (i + 2) = 0 ∧ c.dd N (i + 1) = 0 ∧
    c.dd N (i + 2) = 0 ∧ c.Pp N (i + 1) = 0 ∧ c.Pp N (i + 2) = 0 ∧
    c.defic (i + 1) 0 N = c.defic (i + 2) 0 N ∧
    ((c.ee (i + 1) = 0 ∧ c.ee (i + 2) = 0) ∨ (c.ee i = 0 ∧ c.ee (i + 1) = 1 ∧ c.ee (i + 2) = 1))

theorem pairCond_same (hN : c.Cut N) (i : Fin 3) (h : c.PairCond N i) : c.S (i + 1) = c.S (i + 2) := by
  obtain ⟨hL, hs1, hs2, hd1, hd2, hP1, hP2, hH, -⟩ := h
  have hm : c.m (i + 1) = c.m (i + 2) := by unfold m; rw [hL]
  have full : ∀ j, c.Pp N j = 0 → ∀ x, c.qp ≤ x → x ≤ N - c.m j → x ∈ c.S j := by
    intro j hj x h1 h2; by_contra hx
    have := card_pos.2 ⟨x, (by simp only [mem_filter, mem_Icc]; exact ⟨⟨h1, h2⟩, hx⟩ :
      x ∈ (Icc c.qp (N - c.m j)).filter (· ∉ c.S j))⟩
    unfold Pp holes at hj; omega
  refine sides_equal_gen hN i hL hs1 hs2 hd1 hd2 (fun x h1 h2 => ?_) hH
  exact ⟨fun _ => full _ hP2 x h1 (by rw [← hm]; exact h2), fun _ => full _ hP1 x h1 h2⟩

/-- Basic facts used by every case. -/
structure SpFacts (c : LiftCfg p) (N d : ℤ) : Prop where
  hN : c.Cut N
  hsp : c.Sparse N
  hd : 2 ≤ d
  hdiv : c.DivCut N d
  e_nonneg : ∀ i, 0 ≤ c.ee i
  D_odd : Odd (c.D 0 + c.D 1 + c.D 2)
  three : ∃ i0, 3 ≤ (c.Fs N i0).card

variable {d : ℤ}

theorem SpFacts.bt_nonneg (F : c.SpFacts N d) (i : Fin 3) : 0 ≤ c.bt N i := by
  have := F.e_nonneg i; have := dd_nonneg F.hN (i + 1); have := dd_nonneg F.hN (i + 2)
  unfold bt; omega

theorem Pp_nonneg (i : Fin 3) : 0 ≤ c.Pp N i := by unfold Pp holes; exact Int.natCast_nonneg _

theorem os_bounds (i : Fin 3) : 0 ≤ c.os i ∧ c.os i ≤ 1 := by
  unfold os; constructor <;> omega

/-- `d = 2` from a large high sum with no low holes after `q`. -/
theorem SpFacts.d_two (F : c.SpFacts N d) (i : Fin 3) (hP : c.Pp N i = 0) (M : ℤ)
    (hM : c.D i + c.aa ≤ M) (hlt : M < 3 * ((c.Fs N i).card - 1)) : d = 2 := by
  have k := Fs_card_le_div F.hN F.hsp F.hd F.hdiv i hP
  have hd0 : 0 < d := by have := F.hd; omega
  have hDa : 0 ≤ c.D i + c.aa := by have := F.hN.hDnn i; have := aa_nonneg (c := c); omega
  have hm : (c.D i + c.aa) / d * d ≤ c.D i + c.aa := Int.ediv_mul_le _ hd0.ne'
  have h0 : 0 ≤ (c.D i + c.aa) / d := Int.ediv_nonneg hDa hd0.le
  by_contra hne
  have h3 : 3 ≤ d := by have := F.hd; omega
  nlinarith

/-- Identities of HIGHSPARSE at `X, X+1, X+2`. -/
theorem sp_ids (hN : c.Cut N) (X : Fin 3) :
    c.bt N X + 2 * c.th N X + 2 * c.ws N X + c.os X =
      3 * c.hc N X - (c.hc N X + c.hc N (X + 1) + c.hc N (X + 2)) + 1 - c.aa + c.Pp N X -
        (c.Pp N X + c.Pp N (X + 1) + c.Pp N (X + 2)) - c.sig (X + 1) - c.sig (X + 2) ∧
    c.bt N (X + 1) + 2 * c.th N (X + 1) + 2 * c.ws N (X + 1) + c.os (X + 1) =
      3 * c.hc N (X + 1) - (c.hc N X + c.hc N (X + 1) + c.hc N (X + 2)) + 1 - c.aa + c.Pp N (X + 1) -
        (c.Pp N X + c.Pp N (X + 1) + c.Pp N (X + 2)) - c.sig (X + 2) - c.sig X ∧
    c.bt N (X + 2) + 2 * c.th N (X + 2) + 2 * c.ws N (X + 2) + c.os (X + 2) =
      3 * c.hc N (X + 2) - (c.hc N X + c.hc N (X + 1) + c.hc N (X + 2)) + 1 - c.aa + c.Pp N (X + 2) -
        (c.Pp N X + c.Pp N (X + 1) + c.Pp N (X + 2)) - c.sig X - c.sig (X + 1) := by
  obtain ⟨d1, d2, d12⟩ := distinct3 X
  have s1 := sum3 (c.hc N) X (X + 1) (X + 2) d1 d2 d12
  have s2 := sum3 (c.Pp N) X (X + 1) (X + 2) d1 d2 d12
  have i0 := sparse_identity hN X
  have i1 := sparse_identity hN (X + 1)
  have i2 := sparse_identity hN (X + 2)
  rw [fin3_11, fin3_12] at i1
  rw [fin3_21, fin3_22] at i2
  refine ⟨by linarith, by linarith, by linarith⟩

/-- `D*_j` from the counts when `θ_j = w_j = 0`. -/
theorem Dstar_of (hN : c.Cut N) (j : Fin 3) (ht : c.th N j = 0) (hw : c.ws N j = 0) :
    c.D j + c.aa = 2 * (c.hc N (j + 1) + c.hc N (j + 2) - 2 - c.Pp N j) + c.os j := by
  have hdo : c.D j + c.aa = 2 * ((c.D j + c.aa) / 2) + (c.D j + c.aa) % 2 := (Int.mul_ediv_add_emod _ _).symm
  unfold th at ht; unfold ws at hw; unfold os; omega

/-- Nonnegativity bundle for the per-side totals. -/
theorem SpFacts.T_nonneg (F : c.SpFacts N d) (i : Fin 3) :
    0 ≤ c.bt N i ∧ 0 ≤ c.th N i ∧ 0 ≤ c.ws N i ∧ 0 ≤ c.os i ∧ c.os i ≤ 1 :=
  ⟨F.bt_nonneg i, th_nonneg F.hN i, ws_nonneg F.hN F.hsp F.hd F.hdiv i, (os_bounds i).1, (os_bounds i).2⟩

/-- The tips of two sides with `h` deficits each and maxima `≤ 2h − 2` at `d = 2` agree. -/
theorem tips_agree (hN : c.Cut N) (hdiv : c.DivCut N 2) (j k : Fin 3) (hh : c.hc N j = c.hc N k)
    (hj : c.mx hN j ≤ 2 * c.hc N j - 2) (hk : c.mx hN k ≤ 2 * c.hc N k - 2) :
    c.defic j 0 N = c.defic k 0 N := by
  rw [defic_evens hN hdiv j hj, defic_evens hN hdiv k hk, hh]

/-- The `D`'s determine the diameters. -/
theorem L_eq_of_D (j k : Fin 3) (h : c.D j = c.D k) : c.L j = c.L k := by unfold D at h; omega

/-- Case B of HIGHSPARSE (one unit of low slack, l.59–65). -/
theorem case_B (F : c.SpFacts N d) (ha : c.aa = 0) (W : Fin 3) (hs1 : c.sig (W + 1) = 0)
    (hs2 : c.sig (W + 2) = 0) (hP1 : c.Pp N (W + 1) = 0) (hP2 : c.Pp N (W + 2) = 0)
    (hW : c.sig W + c.Pp N W = 1)
    (hz : ∀ i, c.bt N i = 0 ∧ c.th N i = 0 ∧ c.ws N i = 0) : c.PairCond N W := by
  have hN := F.hN
  obtain ⟨i0, h3⟩ := F.three
  obtain ⟨d1, d2, d12⟩ := distinct3 W
  obtain ⟨e0, e1, e2⟩ := sp_ids hN W
  obtain ⟨b0, t0, w0⟩ := hz W; obtain ⟨b1, t1, w1⟩ := hz (W + 1); obtain ⟨b2, t2, w2⟩ := hz (W + 2)
  have o0 := os_bounds (c := c) W; have o1 := os_bounds (c := c) (W + 1)
  have o2 := os_bounds (c := c) (W + 2)
  have sW := sig_nonneg (c := c) W; have pW := Pp_nonneg (c := c) (N := N) W
  rw [ha, hs1, hs2, hP1, hP2, b0, t0, w0] at e0
  rw [ha, hs2, hP1, hP2, b1, t1, w1] at e1
  rw [ha, hs1, hP1, hP2, b2, t2, w2] at e2
  -- all `h` equal, `o_W = 1`
  have hh1 : c.hc N (W + 1) = c.hc N W := by omega
  have hh2 : c.hc N (W + 2) = c.hc N W := by omega
  have oW : c.os (W + 1) = 0 ∧ c.os (W + 2) = 0 := by omega
  set h := c.hc N W
  -- `h ≥ 2`
  have hall : ∀ i, (c.Fs N i).card = (2 * h - 1 : ℤ) := by
    intro i
    have := (hz i).2.1; unfold th at this
    have : c.hc N (i + 1) + c.hc N (i + 2) = 2 * h := by
      have : i = W ∨ i = W + 1 ∨ i = W + 2 := by fin_cases W <;> fin_cases i <;> simp
      rcases this with rfl | rfl | rfl
      · omega
      · rw [fin3_11, fin3_12]; omega
      · rw [fin3_21, fin3_22]; omega
    omega
  have hh2' : 2 ≤ h := by have := hall i0; omega
  -- `D*` of the two other sides
  have D1 := Dstar_of hN (W + 1) t1 w1
  have D2 := Dstar_of hN (W + 2) t2 w2
  rw [fin3_11, fin3_12, hP1, ha, oW.1] at D1
  rw [fin3_21, fin3_22, hP2, ha, oW.2] at D2
  -- `d = 2`
  have hd2 : d = 2 := F.d_two (W + 1) hP1 (4 * h - 4) (by rw [ha]; omega) (by rw [hall]; omega)
  have hdiv2 : c.DivCut N 2 := hd2 ▸ F.hdiv
  -- maxima
  have m0 := mx_ge hN F.hd F.hdiv W
  have m1 := mx_ge hN F.hd F.hdiv (W + 1)
  have m2 := mx_ge hN F.hd F.hdiv (W + 2)
  have s1 := Fs_le_of_Pp hN F.hsp (W + 1) hP1 _ (mx_add_mem hN (W + 1))
  have s2 := Fs_le_of_Pp hN F.hsp (W + 2) hP2 _ (mx_add_mem hN (W + 2))
  rw [fin3_11, fin3_12, ha] at s1
  rw [fin3_21, fin3_22, ha] at s2
  have bt0 := F.e_nonneg W; have bt1 := F.e_nonneg (W + 1); have bt2 := F.e_nonneg (W + 2)
  have dd0 := dd_nonneg hN W; have dd1 := dd_nonneg hN (W + 1); have dd2 := dd_nonneg hN (W + 2)
  unfold bt at b0 b1 b2
  rw [fin3_11, fin3_12] at b1; rw [fin3_21, fin3_22] at b2
  refine ⟨L_eq_of_D _ _ (by omega), hs1, hs2, by omega, by omega, hP1, hP2,
    tips_agree hN hdiv2 _ _ (by omega) (by omega) (by omega), Or.inl ⟨by omega, by omega⟩⟩

/-- Case A, all `h` equal (HIGHSPARSE l.51–55): two sides coincide. -/
theorem case_A_eq (F : c.SpFacts N d) (ha : c.aa = 0) (hP : ∀ i, c.Pp N i = 0)
    (hs : ∀ i, c.sig i = 0) (X : Fin 3) (hh1 : c.hc N (X + 1) = c.hc N X)
    (hh2 : c.hc N (X + 2) = c.hc N X) (hoX : c.os X = 1)
    (hodd : c.os (X + 1) = c.os (X + 2)) : c.PairCond N X := by
  have hN := F.hN
  obtain ⟨i0, h3⟩ := F.three
  obtain ⟨d1, d2, d12⟩ := distinct3 X
  obtain ⟨e0, e1, e2⟩ := sp_ids hN X
  obtain ⟨b0n, t0n, w0n, o0n, o0x⟩ := F.T_nonneg X
  obtain ⟨b1n, t1n, w1n, o1n, o1x⟩ := F.T_nonneg (X + 1)
  obtain ⟨b2n, t2n, w2n, o2n, o2x⟩ := F.T_nonneg (X + 2)
  rw [ha, hP, hP, hP, hs, hs] at e0 e1 e2
  set h := c.hc N X
  have t0 : c.th N X = 0 := by omega
  have t1 : c.th N (X + 1) = 0 := by omega
  have t2 : c.th N (X + 2) = 0 := by omega
  have w0 : c.ws N X = 0 := by omega
  have w1 : c.ws N (X + 1) = 0 := by omega
  have w2 : c.ws N (X + 2) = 0 := by omega
  have b0 : c.bt N X = 0 := by omega
  -- `h ≥ 2`
  have hFc : ∀ i, c.th N i = 0 → (c.Fs N i).card = (2 * h - 1 : ℤ) := by
    intro i hti; unfold th at hti
    have : c.hc N (i + 1) + c.hc N (i + 2) = 2 * h := by
      have : i = X ∨ i = X + 1 ∨ i = X + 2 := by fin_cases X <;> fin_cases i <;> simp
      rcases this with rfl | rfl | rfl
      · omega
      · rw [fin3_11, fin3_12]; omega
      · rw [fin3_21, fin3_22]; omega
    omega
  have hti0 : c.th N i0 = 0 := by
    have : i0 = X ∨ i0 = X + 1 ∨ i0 = X + 2 := by fin_cases X <;> fin_cases i0 <;> simp
    rcases this with rfl | rfl | rfl <;> assumption
  have hh2' : 2 ≤ h := by have := hFc i0 hti0; omega
  have D0 := Dstar_of hN X t0 w0
  have D1 := Dstar_of hN (X + 1) t1 w1
  have D2 := Dstar_of hN (X + 2) t2 w2
  rw [hP, ha] at D0 D1 D2
  rw [fin3_11, fin3_12] at D1; rw [fin3_21, fin3_22] at D2
  have hd2 : d = 2 := F.d_two X (hP X) (4 * h - 3) (by rw [ha]; omega) (by rw [hFc X t0]; omega)
  have hdiv2 : c.DivCut N 2 := hd2 ▸ F.hdiv
  have m0 := mx_ge hN F.hd F.hdiv X
  have m1 := mx_ge hN F.hd F.hdiv (X + 1)
  have m2 := mx_ge hN F.hd F.hdiv (X + 2)
  have ev1 := hdiv2 _ _ (mx_mem hN (X + 1))
  have ev2 := hdiv2 _ _ (mx_mem hN (X + 2))
  have s0 := Fs_le_of_Pp hN F.hsp X (hP X) _ (mx_add_mem hN X)
  rw [ha] at s0
  have en0 := F.e_nonneg X; have en1 := F.e_nonneg (X + 1); have en2 := F.e_nonneg (X + 2)
  have dd0 := dd_nonneg hN X; have dd1 := dd_nonneg hN (X + 1); have dd2 := dd_nonneg hN (X + 2)
  have bb1 : c.bt N (X + 1) + c.os (X + 1) = 1 := by omega
  have bb2 : c.bt N (X + 2) + c.os (X + 2) = 1 := by omega
  unfold bt at b0 bb1 bb2
  rw [fin3_11, fin3_12] at bb1; rw [fin3_21, fin3_22] at bb2
  refine ⟨L_eq_of_D _ _ (by omega), hs _, hs _, by omega, by omega, hP _, hP _,
    tips_agree hN hdiv2 _ _ (by omega) (by omega) (by omega), ?_⟩
  rcases (show c.os (X + 1) = 0 ∨ c.os (X + 1) = 1 by omega) with ho | ho
  · rcases (show c.dd N X = 0 ∨ c.dd N X = 1 by omega) with hd | hd
    · exact Or.inr ⟨by omega, by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩

/-- Case A, sizes `h, h, h+1` (HIGHSPARSE l.57): two sides coincide. -/
theorem case_A_ne (F : c.SpFacts N d) (ha : c.aa = 0) (hP : ∀ i, c.Pp N i = 0)
    (hs : ∀ i, c.sig i = 0) (X : Fin 3) (hh1 : c.hc N (X + 2) = c.hc N (X + 1))
    (hhX : c.hc N X = c.hc N (X + 1) + 1) : c.PairCond N X := by
  have hN := F.hN
  obtain ⟨d1, d2, d12⟩ := distinct3 X
  obtain ⟨e0, e1, e2⟩ := sp_ids hN X
  obtain ⟨b0n, t0n, w0n, o0n, o0x⟩ := F.T_nonneg X
  obtain ⟨b1n, t1n, w1n, o1n, o1x⟩ := F.T_nonneg (X + 1)
  obtain ⟨b2n, t2n, w2n, o2n, o2x⟩ := F.T_nonneg (X + 2)
  rw [ha, hP, hP, hP, hs, hs] at e0 e1 e2
  set h := c.hc N (X + 1)
  have hh0 := hc_pos hN (X + 1)
  have t1 : c.th N (X + 1) = 0 := by omega
  have t2 : c.th N (X + 2) = 0 := by omega
  have w1 : c.ws N (X + 1) = 0 := by omega
  have w2 : c.ws N (X + 2) = 0 := by omega
  have b1 : c.bt N (X + 1) = 0 := by omega
  have b2 : c.bt N (X + 2) = 0 := by omega
  have oo1 : c.os (X + 1) = 0 := by omega
  have oo2 : c.os (X + 2) = 0 := by omega
  have D1 := Dstar_of hN (X + 1) t1 w1
  have D2 := Dstar_of hN (X + 2) t2 w2
  rw [hP, ha] at D1 D2
  rw [fin3_11, fin3_12] at D1; rw [fin3_21, fin3_22] at D2
  have hF1 : (c.Fs N (X + 1)).card = (2 * h : ℤ) := by
    unfold th at t1; rw [fin3_11, fin3_12] at t1; omega
  have hd2 : d = 2 := F.d_two (X + 1) (hP _) (4 * h - 2) (by rw [ha]; omega) (by rw [hF1]; omega)
  have hdiv2 : c.DivCut N 2 := hd2 ▸ F.hdiv
  have m0 := mx_ge hN F.hd F.hdiv X
  have m1 := mx_ge hN F.hd F.hdiv (X + 1)
  have m2 := mx_ge hN F.hd F.hdiv (X + 2)
  have s1 := Fs_le_of_Pp hN F.hsp (X + 1) (hP _) _ (mx_add_mem hN (X + 1))
  have s2 := Fs_le_of_Pp hN F.hsp (X + 2) (hP _) _ (mx_add_mem hN (X + 2))
  rw [fin3_11, fin3_12, ha] at s1
  rw [fin3_21, fin3_22, ha] at s2
  have en1 := F.e_nonneg (X + 1); have en2 := F.e_nonneg (X + 2)
  have dd0 := dd_nonneg hN X; have dd1 := dd_nonneg hN (X + 1); have dd2 := dd_nonneg hN (X + 2)
  unfold bt at b1 b2
  rw [fin3_11, fin3_12] at b1; rw [fin3_21, fin3_22] at b2
  refine ⟨L_eq_of_D _ _ (by omega), hs _, hs _, by omega, by omega, hP _, hP _,
    tips_agree hN hdiv2 _ _ (by omega) (by omega) (by omega), Or.inl ⟨by omega, by omega⟩⟩

/-- Case `a = 1` (`q = −2`, HIGHSPARSE l.40–42). -/
theorem case_a1 (F : c.SpFacts N d) (ha : c.aa = 1) : c.PairCond N 0 := by
  have hN := F.hN
  have htot := sparse_total hN
  have T0 := F.T_nonneg 0; have T1 := F.T_nonneg 1; have T2 := F.T_nonneg 2
  have P0 := Pp_nonneg (c := c) (N := N) 0; have P1 := Pp_nonneg (c := c) (N := N) 1
  have P2 := Pp_nonneg (c := c) (N := N) 2
  have s0 := sig_nonneg (c := c) 0; have s1 := sig_nonneg (c := c) 1; have s2 := sig_nonneg (c := c) 2
  rw [ha] at htot
  have hP : ∀ i, c.Pp N i = 0 := by intro i; fin_cases i <;> simp <;> omega
  have hs : ∀ i, c.sig i = 0 := by intro i; fin_cases i <;> simp <;> omega
  have hz : ∀ i, c.bt N i = 0 ∧ c.th N i = 0 ∧ c.ws N i = 0 ∧ c.os i = 0 := by
    intro i; fin_cases i <;> simp <;> omega
  obtain ⟨i0, h3⟩ := F.three
  obtain ⟨e0, e1, e2⟩ := sp_ids hN 0
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl] at e0 e1 e2
  rw [ha, hP, hP, hP, hs, hs, (hz 0).1, (hz 0).2.1, (hz 0).2.2.1, (hz 0).2.2.2] at e0
  rw [ha, hP, hP, hP, hs, hs, (hz 1).1, (hz 1).2.1, (hz 1).2.2.1, (hz 1).2.2.2] at e1
  rw [ha, hP, hP, hP, hs, hs, (hz 2).1, (hz 2).2.1, (hz 2).2.2.1, (hz 2).2.2.2] at e2
  set h := c.hc N 0
  have hFc : ∀ i, (c.Fs N i).card = (2 * h - 1 : ℤ) := by
    intro i; have := (hz i).2.1; unfold th at this
    fin_cases i <;> simp at this ⊢ <;> omega
  have hh2' : 2 ≤ h := by have := hFc i0; omega
  have D0 := Dstar_of hN 0 (hz 0).2.1 (hz 0).2.2.1
  have D1 := Dstar_of hN 1 (hz 1).2.1 (hz 1).2.2.1
  have D2 := Dstar_of hN 2 (hz 2).2.1 (hz 2).2.2.1
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at D0 D1 D2
  rw [hP, ha, (hz 0).2.2.2] at D0; rw [hP, ha, (hz 1).2.2.2] at D1; rw [hP, ha, (hz 2).2.2.2] at D2
  have hd2 : d = 2 := F.d_two 0 (hP 0) (4 * h - 4) (by rw [ha]; omega) (by rw [hFc 0]; omega)
  have hdiv2 : c.DivCut N 2 := hd2 ▸ F.hdiv
  have m1 := mx_ge hN F.hd F.hdiv 1
  have m2 := mx_ge hN F.hd F.hdiv 2
  have sm := Fs_le_of_Pp hN F.hsp 0 (hP 0) _ (mx_add_mem hN 0)
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl] at sm
  rw [ha] at sm
  have b0 := (hz 0).1; have b1 := (hz 1).1; have b2 := (hz 2).1
  have en0 := F.e_nonneg 0; have en1 := F.e_nonneg 1; have en2 := F.e_nonneg 2
  have dd0 := dd_nonneg hN 0; have dd1 := dd_nonneg hN 1; have dd2 := dd_nonneg hN 2
  unfold bt at b0 b1 b2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at b0 b1 b2
  refine ⟨L_eq_of_D _ _ (by simp; omega), hs _, hs _, by simp; omega, by simp; omega, hP _, hP _,
    tips_agree hN hdiv2 _ _ (by simp; omega) (by simp; omega) (by simp; omega),
    Or.inl ⟨by simp; omega, by simp; omega⟩⟩

end LiftCfg



end BridgePlan.HalfA

-- ===== HighSparseExact =====

/-!
# HIGHSPARSE, exact cut, for lifted extremal failures (HIGHSPARSE l.11, 38–65)
-/

open Finset

namespace BridgePlan.HalfA

open LowDensity

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N d : ℤ}

theorem exists_pair (F : c.SpFacts N d) : ∃ i, c.PairCond N i := by
  have hN := F.hN
  have htot := sparse_total hN
  obtain ⟨b0, t0, w0, o0, o0'⟩ := F.T_nonneg 0
  obtain ⟨b1, t1, w1, o1, o1'⟩ := F.T_nonneg 1
  obtain ⟨b2, t2, w2, o2, o2'⟩ := F.T_nonneg 2
  have P0 := Pp_nonneg (c := c) (N := N) 0; have P1 := Pp_nonneg (c := c) (N := N) 1
  have P2 := Pp_nonneg (c := c) (N := N) 2
  have s0 := sig_nonneg (c := c) 0; have s1 := sig_nonneg (c := c) 1; have s2 := sig_nonneg (c := c) 2
  have ha0 := aa_nonneg (c := c)
  rcases (show c.aa = 0 ∨ c.aa = 1 by omega) with ha | ha
  swap
  · exact ⟨0, case_a1 F ha⟩
  -- parity of `Σ o`
  have hodd : (c.os 0 + c.os 1 + c.os 2) % 2 = 1 := by
    obtain ⟨k, hk⟩ := F.D_odd
    unfold os; rw [ha]; omega
  obtain ⟨e0, e1, e2⟩ := sp_ids hN 0
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl] at e0 e1 e2
  rw [ha] at e0 e1 e2 htot
  rcases (show c.Pp N 0 + c.Pp N 1 + c.Pp N 2 + (c.sig 0 + c.sig 1 + c.sig 2) = 0 ∨
      c.Pp N 0 + c.Pp N 1 + c.Pp N 2 + (c.sig 0 + c.sig 1 + c.sig 2) = 1 by omega) with h0 | h1
  · have hP : ∀ i, c.Pp N i = 0 := by intro i; fin_cases i <;> simp <;> omega
    have hs : ∀ i, c.sig i = 0 := by intro i; fin_cases i <;> simp <;> omega
    have hp1 := hc_pos (c := c) hN 0; have hp2 := hc_pos (c := c) hN 1; have hp3 := hc_pos (c := c) hN 2
    rcases (show (c.hc N 1 = c.hc N 0 ∧ c.hc N 2 = c.hc N 0) ∨
        (c.hc N 2 = c.hc N 1 ∧ c.hc N 0 = c.hc N 1 + 1) ∨
        (c.hc N 0 = c.hc N 2 ∧ c.hc N 1 = c.hc N 2 + 1) ∨
        (c.hc N 1 = c.hc N 0 ∧ c.hc N 2 = c.hc N 0 + 1) by omega) with hq | hq | hq | hq
    · -- all equal: pick `X` with `o_X = 1`
      rcases (show c.os 0 = 1 ∨ c.os 1 = 1 ∨ c.os 2 = 1 by omega) with ho | ho | ho
      · exact ⟨0, case_A_eq F ha hP hs 0 hq.1 hq.2 ho (by simp; omega)⟩
      · exact ⟨1, case_A_eq F ha hP hs 1 (by simp; omega) (by simp; omega) ho (by simp; omega)⟩
      · exact ⟨2, case_A_eq F ha hP hs 2 (by simp; omega) (by simp; omega) ho (by simp; omega)⟩
    · exact ⟨0, case_A_ne F ha hP hs 0 (by simp; omega) (by simp; omega)⟩
    · exact ⟨1, case_A_ne F ha hP hs 1 (by simp; omega) (by simp; omega)⟩
    · exact ⟨2, case_A_ne F ha hP hs 2 (by simp; omega) (by simp; omega)⟩
  · have hz : ∀ i, c.bt N i = 0 ∧ c.th N i = 0 ∧ c.ws N i = 0 := by
      intro i; fin_cases i <;> simp <;> omega
    rcases (show (c.sig 1 = 0 ∧ c.sig 2 = 0 ∧ c.Pp N 1 = 0 ∧ c.Pp N 2 = 0 ∧ c.sig 0 + c.Pp N 0 = 1) ∨
        (c.sig 2 = 0 ∧ c.sig 0 = 0 ∧ c.Pp N 2 = 0 ∧ c.Pp N 0 = 0 ∧ c.sig 1 + c.Pp N 1 = 1) ∨
        (c.sig 0 = 0 ∧ c.sig 1 = 0 ∧ c.Pp N 0 = 0 ∧ c.Pp N 1 = 0 ∧ c.sig 2 + c.Pp N 2 = 1) by omega)
      with hw | hw | hw
    · exact ⟨0, case_B F ha 0 hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2 hz⟩
    · exact ⟨1, case_B F ha 1 hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2 hz⟩
    · exact ⟨2, case_B F ha 2 hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2 hz⟩

end LiftCfg

/-- **HIGHSPARSE, exact cut** (HIGHSPARSE l.11, 38–65): for a lifted extremal failure
(`r ≥ 10`) there is no cut `N` (`Cut`) through which every upper deficit is at most `N/2` and a multiple
of a common `d ≥ 2`. Input: block B2's `loss_ge_three`. -/
theorem highsparse_exact (hL3 : LossGeThreeStmt) {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}
    (hE : Extremal A B C) (c : LiftCfg p) (hc : c.IsLiftOf (side A B C)) (hr : 10 ≤ trioR A B C)
    (N d : ℤ) (hN : c.Cut N) (hsp : c.Sparse N) (hd : 2 ≤ d) (hdiv : c.DivCut N d) : False := by
  have hS := sizeHyp_of_extremal hL3 hE c hc hr (by omega) hN hdiv
  obtain ⟨i0, hi0⟩ := LiftCfg.exists_max c
  have h3 := LiftCfg.Fs_ge_three hN i0 (lastHoleLift_proved hL3 p A B C c hE hc hr i0 hi0)
  have F : c.SpFacts N d := ⟨hN, hsp, hd, hdiv, hS.e_nonneg, hS.D_odd, ⟨i0, h3⟩⟩
  obtain ⟨i, hi⟩ := LiftCfg.exists_pair F
  exact corrections_contra hE c hc (by omega) i (LiftCfg.pairCond_same hN i hi) hi.2.2.2.2.2.2.2.2

end BridgePlan.HalfA
