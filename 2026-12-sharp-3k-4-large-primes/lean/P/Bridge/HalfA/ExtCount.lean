import P.Bridge.HalfA.Endpoint2

/-!
# ENDPOINT exterior: the count (2) (ENDPOINT l.35–38)

`ExchangeGainStmt` is the exchange estimate `Minimal.exchange`: replacing a side by a nonempty proper subset `S` of
size `m` and growing the other two sides while keeping `0 ∉ S + U + V` gains at most
`t − 1 + max(1, R − m)`, `t = x − m`, `R = r + 3`.

The count (2) in the exterior case `P < q < p`, `a = q − P`: for `0 ≤ n < a`, `n < L_X`,
`n − D_Z ≤ 2 |S_X ∩ [0, n]| − 1`. Delete the points of `X` through `n`, add `q − m` to `Z`
(`D_Z < m ≤ n`): these lie in `(L_Z, p)`, and `x + y − m ∈ (0, p)` for the remaining `x > n`.
-/

open Finset

namespace BridgePlan.HalfA

open LowDensity

/-- **EXCHANGE (1)** (statement). -/
def ExchangeGainStmt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)), Extremal A B C → ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    ∀ S U V : Finset (ZMod p), S ⊆ side A B C i → S ≠ side A B C i → S.Nonempty →
      side A B C j ⊆ U → side A B C k ⊆ V → (∀ s ∈ S, ∀ u ∈ U, ∀ v ∈ V, s + u + v ≠ 0) →
        ((U.card : ℤ) - (side A B C j).card) + ((V.card : ℤ) - (side A B C k).card) ≤
          ((side A B C i).card : ℤ) - S.card + max 1 (trioR A B C + 3 - S.card) - 1

-- ===== ExteriorCount =====

theorem zsum3 {p : ℕ} (f : Fin 3 → ZMod p) (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    f X + f Y + f Z = f 0 + f 1 + f 2 := by
  fin_cases X <;> fin_cases Y <;> fin_cases Z <;> simp at hXY hXZ hYZ ⊢ <;> ring

theorem zmod_ne_of_range {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0) {u : ℤ} (h0 : 0 < u) (h1 : u < p) :
    d * (u : ZMod p) ≠ 0 := by
  intro h
  rcases mul_eq_zero.1 h with h | h
  · exact hd h
  · rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    obtain ⟨k, hk⟩ := h
    rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
    · nlinarith
    · subst hk0; omega
    · nlinarith

theorem zmod_inj_of_range {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0) (τ : ZMod p) {u v : ℤ}
    (hu : 0 ≤ u ∧ u < p) (hv : 0 ≤ v ∧ v < p) (h : d * (u : ZMod p) + τ = d * (v : ZMod p) + τ) : u = v := by
  have h1 : (u : ZMod p) = v := mul_left_cancel₀ hd (add_right_cancel h)
  rw [ZMod.intCast_eq_intCast_iff'] at h1
  rw [← Int.emod_eq_of_lt hu.1 hu.2, ← Int.emod_eq_of_lt hv.1 hv.2]; exact h1

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p}

/-- **The count (2), low end** (ENDPOINT l.35–38). -/
theorem low_count (hEG : ExchangeGainStmt) [Fact p.Prime] {A B C : Finset (ZMod p)} (hE : Extremal A B C)
    (hc : c.IsLiftOf (side A B C)) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {n : ℤ}
    (hn0 : 0 ≤ n) (hna : n < c.q - c.P) (hnL : n < c.L i) (hDk : 0 ≤ c.D k) (hqp : c.q < p)
    (hee : c.r + 3 ≤ c.sz i) :
    n - c.D k ≤ 2 * (((c.S i).filter (· ≤ n)).card : ℤ) - 1 := by
  classical
  have ht1 : (1 : ℤ) ≤ ((c.S i).filter (· ≤ n)).card := by
    have : (0 : ℤ) ∈ (c.S i).filter (· ≤ n) := mem_filter.2 ⟨c.zero_mem i, hn0⟩
    exact_mod_cast card_pos.2 ⟨0, this⟩
  rcases le_or_gt n (c.D k) with hnD | hnD
  · linarith
  have hcard := c.card_of_lift hc
  have hrr := c.r_of_lift hc
  obtain ⟨d, hd, t, hX, hq⟩ := hc
  have hLk := c.L_lt k
  have hLk0 := c.L_nonneg k
  have hDdef : c.D k = c.P - c.L k := rfl
  have hLsum : c.L i + c.L j + c.L k = c.P + p := by
    have := sum3 c.L i j k hij hik hjk; unfold P; linarith
  have ht3 : t i + t j + t k = t 0 + t 1 + t 2 := zsum3 t i j k hij hik hjk
  set Si' := (c.S i).filter (fun x => n < x) with hSi'
  set S := Si'.image (fun z : ℤ => d * (z : ZMod p) + t i) with hS
  set Vn := (Ioc (c.D k) n).image (fun m : ℤ => d * ((c.q - m : ℤ) : ZMod p) + t k) with hVn
  have hinj : ∀ l : Fin 3, ∀ z ∈ c.S l, ∀ z' ∈ c.S l,
      d * (z : ZMod p) + t l = d * (z' : ZMod p) + t l → z = z' := by
    intro l z hz z' hz' h
    have := c.sub l z hz; have := c.sub l z' hz'; have := c.L_lt l
    exact zmod_inj_of_range hd (t l) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h
  have hSsub : S ⊆ side A B C i := by
    rw [hX i]; exact image_subset_image (filter_subset _ _)
  have hScard : S.card = Si'.card := by
    apply card_image_of_injOn
    intro z hz z' hz' h
    exact hinj i z (mem_filter.1 hz).1 z' (mem_filter.1 hz').1 h
  have hSne : S ≠ side A B C i := by
    intro h
    have h0 : d * ((0 : ℤ) : ZMod p) + t i ∈ side A B C i := by
      rw [hX i]; exact mem_image.2 ⟨0, c.zero_mem i, rfl⟩
    rw [← h] at h0
    obtain ⟨z, hz, hz'⟩ := mem_image.1 h0
    have := hinj i z (mem_filter.1 hz).1 0 (c.zero_mem i) hz'
    have := (mem_filter.1 hz).2; omega
  have hSnon : S.Nonempty := ⟨_, mem_image.2 ⟨c.L i, mem_filter.2 ⟨c.L_mem i, hnL⟩, rfl⟩⟩
  have hVncard : Vn.card = (Ioc (c.D k) n).card := by
    apply card_image_of_injOn
    intro m hm m' hm' h
    simp only [coe_Ioc, Set.mem_Ioc] at hm hm'
    have := zmod_inj_of_range hd (t k) (u := c.q - m) (v := c.q - m') ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ h
    linarith
  have hdisj : Disjoint (side A B C k) Vn := by
    rw [disjoint_left]; intro v hv hv'
    rw [hX k] at hv
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hv
    obtain ⟨m, hm, hm'⟩ := mem_image.1 hv'
    rw [mem_Ioc] at hm
    obtain ⟨hz1, hz2⟩ := c.sub k z hz
    obtain ⟨hm1, hm2⟩ := hm
    have := zmod_inj_of_range hd (t k) (u := c.q - m) (v := z) ⟨by linarith, by linarith⟩ ⟨hz1, by omega⟩ hm'
    linarith
  have hav : ∀ s ∈ S, ∀ u ∈ side A B C j, ∀ v ∈ side A B C k ∪ Vn, s + u + v ≠ 0 := by
    intro s hs u hu v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hs
    rw [hX j] at hu
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hu
    have hx' := mem_filter.1 hx
    have hxr := c.sub i x hx'.1; have hyr := c.sub j y hy
    rcases mem_union.1 hv with hv | hv
    · rw [hX k] at hv
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hv
      intro h
      apply c.avoid_any i j k hij hik hjk hx'.1 hy hz
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have h2 : d * (((x + y + z - c.q : ℤ)) : ZMod p) = 0 := by
        push_cast
        linear_combination h - ht3 - hq
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 hd
      · exact h3
    · obtain ⟨m, hm, rfl⟩ := mem_image.1 hv
      rw [mem_Ioc] at hm
      have hne := zmod_ne_of_range hd (u := x + y - m) (by linarith) (by linarith)
      intro h; apply hne
      push_cast at h ⊢
      linear_combination h - ht3 - hq
  have hex := hEG p A B C hE i j k hij hik hjk S (side A B C j) (side A B C k ∪ Vn) hSsub hSne hSnon
    (subset_refl _) subset_union_left hav
  rw [card_union_of_disjoint hdisj, hVncard, hScard, hcard i] at hex
  have hIoc : ((Ioc (c.D k) n).card : ℤ) = n - c.D k := by rw [Int.card_Ioc]; omega
  have hsplit := card_filter_add_card_filter_not (s := c.S i) (fun x => x ≤ n)
  have hSi'eq : Si' = (c.S i).filter (fun x => ¬ x ≤ n) := by
    rw [hSi']; apply filter_congr; intro x _; omega
  rw [← hSi'eq] at hsplit
  have hsz : c.sz i = (c.S i).card := rfl
  push_cast at hex hIoc hsplit
  rw [← hrr] at hex
  have hm1 : c.r + 3 - (Si'.card : ℤ) ≤ ((c.S i).filter (· ≤ n)).card := by
    have : ((c.S i).card : ℤ) = ((c.S i).filter (· ≤ n)).card + Si'.card := by exact_mod_cast hsplit.symm
    linarith
  have hmax : max 1 (c.r + 3 - (Si'.card : ℤ)) ≤ ((c.S i).filter (· ≤ n)).card := max_le ht1 hm1
  have : ((c.S i).card : ℤ) = ((c.S i).filter (· ≤ n)).card + Si'.card := by exact_mod_cast hsplit.symm
  linarith

/-- **The count (2), high end**: the low end of the reversed lift (`q ↦ Σ L − q`, so `a ↔ b`). -/
theorem high_count (hEG : ExchangeGainStmt) [Fact p.Prime] {A B C : Finset (ZMod p)} (hE : Extremal A B C)
    (hc : c.IsLiftOf (side A B C)) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {n : ℤ}
    (hn0 : 0 ≤ n) (hnb : n < (p : ℤ) - c.q) (hnL : n < c.L i) (hDk : 0 ≤ c.D k) (hPq : c.P < c.q)
    (hee : c.r + 3 ≤ c.sz i) :
    n - c.D k ≤ 2 * (((c.V i).filter (· ≤ n)).card : ℤ) - 1 := by
  have hP : c.rev.P = c.P := rfl
  have hq : c.rev.q = c.L 0 + c.L 1 + c.L 2 - c.q := rfl
  have hPdef : c.P = c.L 0 + c.L 1 + c.L 2 - p := rfl
  have hr : c.rev.r = c.r := by
    show (p : ℤ) - c.rev.sz 0 - c.rev.sz 1 - c.rev.sz 2 = p - c.sz 0 - c.sz 1 - c.sz 2
    rw [c.rev_sz 0, c.rev_sz 1, c.rev_sz 2]
  have h := low_count (c := c.rev) hEG hE (c.rev_lift hc) hij hik hjk hn0 (by rw [hP, hq]; linarith)
    hnL hDk (by rw [hq]; linarith) (by rw [hr, c.rev_sz i]; exact hee)
  exact h

end LiftCfg

end BridgePlan.HalfA
