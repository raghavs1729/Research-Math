import P.Bridge.Finite.LLm2c

/-!
# Lemma L, the case `l = m − 2`: the periodic case is impossible

The count of `LLm2c` (`P2.false`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace P2

variable {l m a b p hk K t : ℤ} {A B : Finset ℤ} (h : P2 l m a b p A B hk K t)
include h

/-- The classes `c ∉ V` with `c − 1 ∈ V`. -/
noncomputable def J (K : ℤ) (B : Finset ℤ) : Finset ℤ :=
  (Ico 0 K).filter (fun c => c ∉ resid B K ∧ (c - 1) % K ∈ resid B K)

theorem J_sub : J K B ⊆ resid (A + B) K := by
  intro c hc
  obtain ⟨hc1, -, hc3⟩ := mem_filter.1 hc
  obtain ⟨y, hy, e⟩ := mem_resid.1 hc3
  refine mem_resid.2 ⟨1 + y, add_mem_add h.m2.A1 hy, ?_⟩
  obtain ⟨h0, h1⟩ := mem_Ico.1 hc1
  rw [Int.add_emod, e, ← Int.add_emod, show 1 + (c - 1) = c by ring, Int.emod_eq_of_lt h0 h1]

theorem V_sub : resid B K ⊆ resid (A + B) K := by
  intro c hc
  obtain ⟨y, hy, rfl⟩ := mem_resid.1 hc
  exact mem_resid.2 ⟨0 + y, add_mem_add h.m2.ld.h0A hy, by simp⟩

theorem F_classes : ∀ z ∈ B ∪ B.image (· + 1), z % K ∈ resid B K ∪ J K B := by
  have hK := h.hK
  intro z hz
  rcases mem_union.1 hz with hz | hz
  · exact mem_union.2 (Or.inl (mem_resid.2 ⟨z, hz, rfl⟩))
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    by_cases hc : (y + 1) % K ∈ resid B K
    · exact mem_union.2 (Or.inl hc)
    · refine mem_union.2 (Or.inr (mem_filter.2 ⟨mem_Ico.2 ⟨Int.emod_nonneg _ (by omega),
        Int.emod_lt_of_pos _ hK⟩, hc, ?_⟩))
      refine mem_resid.2 ⟨y, hy, ?_⟩
      rw [Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl K), ← Int.sub_emod]; ring_nf

/-- The ends of `B` above the classes `c − 1`, `c ∈ J`. -/
theorem ends_J : hk * ((J K B).card : ℤ) - 1 ≤ zruns B 1 := by
  have hK := h.hK; have hh := h.hh; have hn := h.hn; have hnp := h.npos
  set E := (J K B ×ˢ range hk.toNat).image (fun q : ℤ × ℕ => (q.1 - 1) % K + (q.2 : ℤ) * K)
  have hEc : E.card = (J K B).card * hk.toNat := by
    rw [card_image_of_injOn, card_product, card_range]
    rintro ⟨c, j⟩ hq ⟨c', j'⟩ hq' e
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hq hq'
    simp only at e
    have hc := mem_Ico.1 (mem_filter.1 hq.1).1
    have hc' := mem_Ico.1 (mem_filter.1 hq'.1).1
    have h1 := congrArg (· % K) e
    simp only [Int.add_mul_emod_self_right, Int.emod_emod_of_dvd _ (dvd_refl K)] at h1
    have hcc : c = c' := by
      have : (c - 1) % K = (c' - 1) % K := h1
      have := Int.ModEq.dvd this.symm
      obtain ⟨k, hk'⟩ := this
      have : k = 0 := by
        have : -1 < k := by by_contra hc0; push Not at hc0; nlinarith
        have : k < 1 := by by_contra hc0; push Not at hc0; nlinarith
        omega
      subst this; linarith
    subst hcc
    have : (j : ℤ) * K = j' * K := by linarith
    have := mul_right_cancel₀ hK.ne' this
    simp only [Prod.mk.injEq, true_and]; exact_mod_cast this
  have hsub : E.erase 1 ⊆ B.filter (fun x => x + 1 ∉ B) := by
    intro x hx
    obtain ⟨hx1, hxE⟩ := mem_erase.1 hx
    obtain ⟨⟨c, j⟩, hq, rfl⟩ := mem_image.1 hxE
    simp only [mem_product, mem_range] at hq
    obtain ⟨hcJ, hj⟩ := hq
    obtain ⟨hc1, hcV, hcV1⟩ := mem_filter.1 hcJ
    obtain ⟨hc0, hcK⟩ := mem_Ico.1 hc1
    have hv0 := Int.emod_nonneg (c - 1) hK.ne'
    have hv1 := Int.emod_lt_of_pos (c - 1) hK
    have hj' : (j : ℤ) < hk := by omega
    have hx0 : 0 ≤ (c - 1) % K + (j : ℤ) * K := by positivity
    have hxn : (c - 1) % K + (j : ℤ) * K < m - 3 := by
      rw [hn]; nlinarith
    have hxK : ((c - 1) % K + (j : ℤ) * K) % K = (c - 1) % K := by
      rw [Int.add_mul_emod_self_right, Int.emod_emod_of_dvd _ (dvd_refl K)]
    have hxB : (c - 1) % K + (j : ℤ) * K ∈ B :=
      h.memB (h.hBfull _ hx0 hxn (by rw [hxK]; exact hcV1)) hx0 hxn hx1
    refine mem_filter.2 ⟨hxB, fun h' => hcV ?_⟩
    have := (mem_resid (X := B) (n := K)).2 ⟨_, h', rfl⟩
    rwa [Int.add_emod, hxK, ← Int.add_emod,
      show c - 1 + 1 = c by ring, Int.emod_eq_of_lt hc0 hcK] at this
  have hz : zruns B 1 = (B.filter (fun x => x + 1 ∉ B)).card := by
    rw [zruns_eq_zends]; rfl
  have := card_le_card hsub
  have h1 := pred_card_le_card_erase (s := E) (a := 1)
  rw [hz]
  have : ((J K B).card * hk.toNat : ℕ) = hk * ((J K B).card : ℤ) := by
    push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring
  omega

set_option maxHeartbeats 1600000 in
/-- **The periodic case is impossible.** -/
theorem false : False := by
  have hK := h.hK; have hh := h.hh; have hn := h.hn; have hnp := h.npos
  have hKt := h.hKt; have hba := h.hba
  obtain ⟨ha, hab, hm, hl, hm26⟩ := h.m2.basics
  set R := resid (A + B) K
  set V := resid B K
  have hR : (R.card : ℤ) = K - 1 := h.hSK
  have hV : (V.card : ℤ) = t := h.hV
  have hVR := h.V_sub; have hJR := h.J_sub
  have hdisj : Disjoint V (J K B) := disjoint_left.2 (fun c hc hc' => (mem_filter.1 hc').2.1 hc)
  have hVJ : V ∪ J K B ⊆ R := union_subset hVR hJR
  have hRI : R ⊆ Ico 0 K := fun c hc => mem_Ico.2 (resid_bd hK hc)
  -- the loss, bounded below class by class
  set D := fun c => ((((A + B).filter (fun s => s % K = c)).card : ℤ) -
    (resid ((A + B).filter (fun s => s % K = c)) (m - 3)).card)
  have hD0 : ∀ c ∈ Ico 0 K, 0 ≤ D c := fun c _ => by
    simp only [D]
    have : (resid ((A + B).filter (fun s => s % K = c)) (m - 3)).card ≤
      ((A + B).filter (fun s => s % K = c)).card := card_image_le
    omega
  have hsum : ((A + B).card : ℤ) - (resid (A + B) (m - 3)).card = ∑ c ∈ Ico 0 K, D c :=
    h.loss_sum
  have h1 : ∑ c ∈ R, D c ≤ ∑ c ∈ Ico 0 K, D c :=
    sum_le_sum_of_subset_of_nonneg hRI (fun c hc _ => hD0 c hc)
  have h2 := sum_sdiff hVJ (f := D)
  have h3 : ∑ c ∈ V ∪ J K B, (((B ∪ B.image (· + 1)).filter (fun z => z % K = c)).card : ℤ) ≤
      ∑ c ∈ V ∪ J K B, D c := sum_le_sum (fun c _ => h.F_loss c)
  have h4 : (((B ∪ B.image (· + 1)).card : ℕ) : ℤ) =
      ∑ c ∈ V ∪ J K B, (((B ∪ B.image (· + 1)).filter (fun z => z % K = c)).card : ℤ) := by
    rw [card_eq_sum_card_fiberwise h.F_classes]; push_cast; rfl
  have h5 : ((R \ (V ∪ J K B)).card : ℤ) * (hk - 2) ≤ ∑ c ∈ R \ (V ∪ J K B), D c := by
    have := sum_le_sum (s := R \ (V ∪ J K B)) (f := fun _ => hk - 2) (g := D) (fun c hc => by
      obtain ⟨hcR, hcn⟩ := mem_sdiff.1 hc
      have hc' := resid_bd hK hcR
      have := h.Tfib hcR
      have := h.resid_fib_le hc'.1 hc'.2
      simp only [D]; omega)
    rw [sum_const, nsmul_eq_mul] at this; exact this
  have hcR : ((R \ (V ∪ J K B)).card : ℤ) = K - 1 - (t + (J K B).card) := by
    have e := card_sdiff_add_card_eq_card hVJ
    rw [card_union_of_disjoint hdisj] at e
    have e' : ((R \ (V ∪ J K B)).card : ℤ) + (V.card + (J K B).card) = R.card := by exact_mod_cast e
    omega
  rw [card_union_shift] at h4
  have hT := h.m2.hT; have hS := h.hS
  have hρ := h.m2.rho.1
  have hE := h.ends_J
  have hcB := h.m2.ld.hcB
  -- the inequality
  have key : (zruns B 1 : ℤ) + (hk - 2) * (t - 1 - (J K B).card) ≤ hk + 1 := by
    rw [hcR] at h5; push_cast at h4; nlinarith
  have hJt : ((J K B).card : ℤ) ≤ t - 1 := by
    have := card_le_card hVJ
    rw [card_union_of_disjoint hdisj] at this; push_cast at this; omega
  have ht2 : t ≤ 2 := by
    by_cases hJ : ((J K B).card : ℤ) ≤ t - 2
    · exfalso
      have : hk - 2 ≤ (hk - 2) * (t - 1 - (J K B).card) := by
        have : 1 ≤ t - 1 - ((J K B).card : ℤ) := by omega
        nlinarith
      omega
    · have hJ' : ((J K B).card : ℤ) = t - 1 := by omega
      rw [hJ'] at key hE
      by_contra hc; push Not at hc
      nlinarith
  -- `t = 2`, `K = 4`, `V = {0, 3}`
  have h0V : (0 : ℤ) ∈ V := mem_resid.2 ⟨0, h.m2.ld.h0B, by simp⟩
  have h3V : 3 % K ∈ V := mem_resid.2 ⟨3, h.h3B, rfl⟩
  have ht2' : t = 2 := by
    by_contra hc
    have ht1 : t = 1 := by omega
    have : ({0, 1} : Finset ℤ) ⊆ V := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0V
      · rw [show K = 2 by omega] at h3V; simpa using h3V
    have := card_le_card this
    rw [card_pair (by norm_num)] at this; omega
  have hK4 : K = 4 := by omega
  rw [hK4] at h3V
  have hV03 : V = {0, 3} := by
    symm; apply eq_of_subset_of_card_le
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0V
      · simpa using h3V
    · rw [card_pair (by norm_num)]; omega
  apply h.m2.hnf
  refine ⟨4, by norm_num, by omega, Or.inr ?_⟩
  have := zruns_le_card_starts B {0, 3} 4 (fun w hw hw4 => by
    have hwb := h.m2.hBb w hw
    have hwV : w % 4 ∈ V := by rw [← hK4]; exact mem_resid.2 ⟨w, hw, rfl⟩
    rw [hV03] at hwV
    simp only [mem_insert, mem_singleton] at hwV ⊢
    by_cases hw4' : 4 ≤ w
    · exfalso; apply hw4
      have hr0 : 0 ≤ w - 4 := by omega
      have hr1 : w - 4 < m - 3 := by omega
      have hrK : (w - 4) % K ∈ resid B K := by
        rw [hK4, show w - 4 = w + 4 * (-1) by ring, Int.add_mul_emod_self_left]
        rw [← hK4]; exact mem_resid.2 ⟨w, hw, by rw [hK4]⟩
      exact h.memB (h.hBfull _ hr0 hr1 hrK) hr0 hr1 (by omega)
    · rcases (show w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 by omega) with e | e | e | e
      · left; exact e
      · exact absurd (e ▸ hw) h.m2.h1B
      · exfalso; rw [e] at hwV; omega
      · right; exact e)
  rw [card_pair (by norm_num)] at this; omega

end P2

end BridgePlan.Finite
