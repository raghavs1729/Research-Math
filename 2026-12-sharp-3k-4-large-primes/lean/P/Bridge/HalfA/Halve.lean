import P.Bridge.HalfA.Hi

-- ===== Halving =====

/-!
# Halving at index two (LIMITFORMS l.61–63)

`M_i` the largest even point of `V_i`; `v ↦ (M_i − v)/2` for even `v`, `(M_i + p − v)/2` for odd `v`. For a
lift with `p`, `q'` odd this gives a new lift `c''` of the same sides in step `2d`, with
`q'' = (Σ M − p − q')/2` (LIMITFORMS: "forbidden lift `(Σ M_X − Q − p)/2`").
-/

open Finset

namespace BridgePlan.HalfA

/-- The halving map. -/
def hv (p : ℕ) (M v : ℤ) : ℤ := if v % 2 = 0 then (M - v) / 2 else (M + p - v) / 2

theorem two_hv {p : ℕ} (hp : (p : ℤ) % 2 = 1) {M v : ℤ} (hM : M % 2 = 0) :
    2 * hv p M v = M - v + (if v % 2 = 0 then 0 else (p : ℤ)) := by
  unfold hv
  split_ifs with h <;> omega

theorem V_card' {p : ℕ} (c : LiftCfg p) (i : Fin 3) : ((c.V i).card : ℤ) = c.sz i := by
  unfold LiftCfg.V LiftCfg.sz
  rw [card_image_of_injective _ (sub_right_injective)]

namespace LiftCfg

variable {p : ℕ} (c : LiftCfg p)

/-- Hypotheses for halving: the largest even points and the parities. -/
structure HalveData (M : Fin 3 → ℤ) : Prop where
  mem : ∀ i, M i ∈ c.V i
  even : ∀ i, M i % 2 = 0
  max : ∀ i, ∀ v ∈ c.V i, v % 2 = 0 → v ≤ M i
  podd : (p : ℤ) % 2 = 1
  qodd : c.q' % 2 = 1

variable {c} {M : Fin 3 → ℤ}

theorem hv_bounds (hM : c.HalveData M) (i : Fin 3) {v : ℤ} (hv' : v ∈ c.V i) :
    0 ≤ hv p (M i) v ∧ hv p (M i) v < p ∧
      (v % 2 = 0 → hv p (M i) v ≤ M i / 2) ∧ (v % 2 ≠ 0 → (M i + p - c.L i) / 2 ≤ hv p (M i) v) := by
  have hr := V_range hv'
  have hMr := V_range (hM.mem i)
  have hLp := c.L_lt i
  have hp := hM.podd
  have he := hM.even i
  unfold hv
  by_cases h : v % 2 = 0
  · have := hM.max i v hv' h
    simp only [h, if_true]
    refine ⟨by omega, by omega, fun _ => by omega, by intro h'; simp_all⟩
  · simp only [h, if_false]
    refine ⟨by omega, by omega, by intro h'; simp_all, fun _ => by omega⟩

theorem hv_inj (hM : c.HalveData M) (i : Fin 3) : Set.InjOn (hv p (M i)) (c.V i) := by
  intro v hv' w hw hvw
  have hr := V_range hv'; have hr' := V_range hw
  have hLp := c.L_lt i
  have hMr := V_range (hM.mem i)
  have hp := hM.podd; have he := hM.even i
  simp only [hv] at hvw
  have hv1 := hM.max i v hv'; have hw1 := hM.max i w hw
  split_ifs at hvw with h1 h2 h2
  · omega
  · have := hv1 h1; omega
  · have := hw1 h2; omega
  · omega

/-- The halved sides. -/
def hS (M : Fin 3 → ℤ) (i : Fin 3) : Finset ℤ := (c.V i).image (hv p (M i))

theorem zero_mem_hS (hM : c.HalveData M) (i : Fin 3) : (0 : ℤ) ∈ c.hS M i := by
  refine mem_image.2 ⟨M i, hM.mem i, ?_⟩
  simp only [hv, hM.even i, if_true, sub_self, Int.zero_ediv]

theorem hS_nonempty (hM : c.HalveData M) (i : Fin 3) : (c.hS M i).Nonempty := ⟨0, c.zero_mem_hS hM i⟩

theorem card_hS (hM : c.HalveData M) (i : Fin 3) : ((c.hS M i).card : ℤ) = c.sz i := by
  unfold hS
  rw [card_image_of_injOn (hv_inj hM i)]
  exact V_card' c i

theorem dvd_of_dvd_two_mul {p w : ℤ} (hp : p % 2 = 1) (h : p ∣ 2 * w) : p ∣ w := by
  have e : w = (p + 1) / 2 * (2 * w) - p * w := by
    have : (p + 1) / 2 * 2 = p + 1 := by omega
    linear_combination (-w) * this
  rw [e]; exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_right p w)

theorem hS_lt (hM : c.HalveData M) (i : Fin 3) : ∀ x ∈ c.hS M i, 0 ≤ x ∧ x < p := by
  intro x hx
  obtain ⟨v, hv', rfl⟩ := mem_image.1 hx
  have := hv_bounds hM i hv'
  exact ⟨this.1, this.2.1⟩

theorem qq_two (hM : c.HalveData M) :
    2 * ((M 0 + M 1 + M 2 - p - c.q') / 2) = M 0 + M 1 + M 2 - p - c.q' := by
  have := hM.podd; have := hM.qodd; have := hM.even 0; have := hM.even 1; have := hM.even 2
  omega

/-- **The halved lift.** -/
def halve (hM : c.HalveData M) : LiftCfg p where
  S := c.hS M
  L := fun i => (c.hS M i).max' (c.hS_nonempty hM i)
  q := (M 0 + M 1 + M 2 - p - c.q') / 2
  sub := fun i x hx => ⟨(c.hS_lt hM i x hx).1, le_max' _ _ hx⟩
  zero_mem := c.zero_mem_hS hM
  L_mem := fun i => max'_mem _ _
  L_lt := fun i => (c.hS_lt hM i _ (max'_mem _ _)).2
  avoid := by
    intro x hx y hy z hz hdiv
    obtain ⟨v0, hv0, rfl⟩ := mem_image.1 hx
    obtain ⟨v1, hv1, rfl⟩ := mem_image.1 hy
    obtain ⟨v2, hv2, rfl⟩ := mem_image.1 hz
    obtain ⟨s0, hs0, rfl⟩ := mem_V.1 hv0
    obtain ⟨s1, hs1, rfl⟩ := mem_V.1 hv1
    obtain ⟨s2, hs2, rfl⟩ := mem_V.1 hv2
    apply c.avoid s0 hs0 s1 hs1 s2 hs2
    have h0 := two_hv (M := M 0) (v := c.L 0 - s0) hM.podd (hM.even 0)
    have h1 := two_hv (M := M 1) (v := c.L 1 - s1) hM.podd (hM.even 1)
    have h2 := two_hv (M := M 2) (v := c.L 2 - s2) hM.podd (hM.even 2)
    have hq2 := c.qq_two hM
    have hq' : c.q' = c.L 0 + c.L 1 + c.L 2 - p - c.q := by unfold q' P; ring
    -- `2 (x + y + z − q'') = −(Σ s − q) + p · (stuff)`
    have h2d := dvd_mul_of_dvd_right hdiv 2
    have key : 2 * (hv p (M 0) (c.L 0 - s0) + hv p (M 1) (c.L 1 - s1) + hv p (M 2) (c.L 2 - s2) -
        (M 0 + M 1 + M 2 - p - c.q') / 2) = (s0 + s1 + s2 - c.q) + p * (2 + (if (c.L 0 - s0) % 2 = 0 then 0 else 1) +
        (if (c.L 1 - s1) % 2 = 0 then 0 else 1) + (if (c.L 2 - s2) % 2 = 0 then 0 else 1)) - 2 * p := by
      rw [mul_sub, mul_add, mul_add, h0, h1, h2, hq2, hq']
      split_ifs <;> ring
    rw [key] at h2d
    set K : ℤ := 2 + (if (c.L 0 - s0) % 2 = 0 then 0 else 1) + (if (c.L 1 - s1) % 2 = 0 then 0 else 1) +
      (if (c.L 2 - s2) % 2 = 0 then 0 else 1)
    have e : s0 + s1 + s2 - c.q = ((s0 + s1 + s2 - c.q) + p * K - 2 * p) - p * K + p * 2 := by ring
    rw [e]
    exact dvd_add (dvd_sub h2d (dvd_mul_right _ _)) (dvd_mul_right _ _)

theorem halve_S (hM : c.HalveData M) (i : Fin 3) : (c.halve hM).S i = c.hS M i := rfl

theorem halve_q (hM : c.HalveData M) : (c.halve hM).q = (M 0 + M 1 + M 2 - p - c.q') / 2 := rfl

theorem halve_sz (hM : c.HalveData M) (i : Fin 3) : (c.halve hM).sz i = c.sz i := by
  unfold sz; exact c.card_hS hM i

/-- **The halved lift is a lift of the same sides** (step `2d`). -/
theorem halve_lift [hp : Fact p.Prime] (hM : c.HalveData M) {X : Fin 3 → Finset (ZMod p)} (hc : c.IsLiftOf X) :
    (c.halve hM).IsLiftOf X := by
  obtain ⟨d, hd, t, hX, hq⟩ := hc
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have h2 := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this
    have := hM.podd; rw [h2] at this; norm_num at this
  refine ⟨2 * d, mul_ne_zero hp2 hd, fun i => t i + d * ((c.L i - M i : ℤ) : ZMod p), fun i => ?_, ?_⟩
  · rw [hX i, halve_S]
    unfold hS V
    rw [image_image, image_image]
    apply image_congr
    intro s _
    simp only [Function.comp_apply]
    push_cast
    have h := two_hv (M := M i) (v := c.L i - s) hM.podd (hM.even i)
    have h' : ((2 * hv p (M i) (c.L i - s) : ℤ) : ZMod p) =
        ((M i - (c.L i - s) + (if (c.L i - s) % 2 = 0 then 0 else (p : ℤ)) : ℤ) : ZMod p) := by rw [h]
    have hpz : ((p : ℤ) : ZMod p) = 0 := by simp
    push_cast at h'
    split_ifs at h' <;> (try simp only [hpz, ZMod.natCast_self, add_zero] at h') <;> linear_combination (-d) * h'
  · rw [halve_q]
    have hq2 := c.qq_two hM
    have hq2' : (2 : ZMod p) * (((M 0 + M 1 + M 2 - p - c.q') / 2 : ℤ) : ZMod p) =
        ((M 0 + M 1 + M 2 - p - c.q' : ℤ) : ZMod p) := by
      have := congrArg (Int.cast : ℤ → ZMod p) hq2
      rw [Int.cast_mul] at this
      exact_mod_cast this
    have hq' : c.q' = c.L 0 + c.L 1 + c.L 2 - p - c.q := by unfold q' P; ring
    have hq'' : ((c.q' : ℤ) : ZMod p) = ((c.L 0 + c.L 1 + c.L 2 - p - c.q : ℤ) : ZMod p) := by rw [hq']
    push_cast at hq2' hq'' ⊢
    linear_combination d * hq2' + hq - d * hq''

end LiftCfg

end BridgePlan.HalfA
