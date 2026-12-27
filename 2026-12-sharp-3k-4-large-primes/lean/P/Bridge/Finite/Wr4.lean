import P.Bridge.Finite.Wr3

/-!
# WRAP core: the partial-coset shape is impossible at the missing class

In the missing-class situation (`|D| = m − 1`, `a = E + 2`, no class outside `P` doubled), suppose
that for a proper divisor `k` of `m` the residues `P`, `Q` are unions of full classes modulo `k`
except over one class `α ∈ U`, resp. `β ∈ V` (w4.tex l.940–953, used again in `lem:wrapmixed`).
Then the class of the missing residue `q` is represented only as `α + β` (a full fibre would fill
it), so `α + β` is uniquely represented and neither fibre is full; every class meets `D`, so
`|W| = k`, and `|P| + |Q| = m` forces `|W| = u + v − 1` (the two partial fibres add up to exactly one
class). Full fibres over a class outside `U` would double a class outside `P`, so
`(U ∖ α) + (V ∖ β) ⊆ U`, and the quotient lemma (2) gives a height (`WD.shape_false`). This avoids
the Kemperman–Scherk theorem used by the source.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- A full class plus a class gives a full class of the sumset. -/
theorem class_full {S1 S2 : Finset ℤ} {m k X Y : ℤ} (hm : 0 < m) (hkd : k ∣ m)
    (hX : 0 ≤ X ∧ X < k) (hXf : ∀ x', 0 ≤ x' → x' < m → x' % k = X → x' ∈ S1)
    (hY : Y ∈ resid S2 k) (hS2 : ∀ y ∈ S2, 0 ≤ y ∧ y < m) :
    ∀ r, 0 ≤ r → r < m → r % k = (X + Y) % k → r ∈ resid (S1 + S2) m := by
  intro r hr0 hr1 hrc
  obtain ⟨y, hy, rfl⟩ := mem_resid.1 hY
  set x' := (r - y) % m with hx'
  have hx'b : 0 ≤ x' ∧ x' < m := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hm⟩
  have hx'c : x' % k = X := by
    have e1 : x' ≡ r - y [ZMOD k] := (Int.mod_modEq (r - y) m).of_dvd hkd
    have e2 : r ≡ X + y % k [ZMOD k] := hrc
    have e3 : y % k ≡ y [ZMOD k] := Int.mod_modEq y k
    have e4 : x' ≡ X [ZMOD k] := by
      have := (e1.trans (e2.sub_right y)).trans (((Int.ModEq.refl X).add e3).sub_right y)
      simpa using this
    rw [e4]; exact Int.emod_eq_of_lt hX.1 hX.2
  have hX' : x' ∈ S1 := hXf x' hx'b.1 hx'b.2 hx'c
  refine mem_resid.2 ⟨x' + y, add_mem_add hX' hy, ?_⟩
  rw [hx', Int.emod_add_emod, sub_add_cancel, Int.emod_eq_of_lt hr0 hr1]

namespace WD

variable {m l a b E : ℤ} {A B : Finset ℤ} (h : WD m l a b E A B)
include h

/-- The missing residue. -/
theorem missing (hD : ((resid (A + B) m).card : ℤ) = m - 1) :
    ∃ q, 0 ≤ q ∧ q < m ∧ q ∉ resid (A + B) m ∧
      ∀ s, 0 ≤ s → s < m → s ≠ q → s ∈ resid (A + B) m := by
  have hm := h.mpos
  have hsub : resid (A + B) m ⊆ Ico 0 m := fun s hs => mem_Ico.2 (resid_bd hm hs)
  have hc : (Ico 0 m).card = (resid (A + B) m).card + 1 := by
    have := Int.card_Ico 0 m
    have e : ((Ico (0 : ℤ) m).card : ℤ) = m := by rw [this]; simp; omega
    omega
  have hsd : (Ico 0 m \ resid (A + B) m).card = 1 := by
    rw [card_sdiff_of_subset hsub]; omega
  obtain ⟨q, hq⟩ := card_eq_one.1 hsd
  have hqm : q ∈ Ico 0 m \ resid (A + B) m := by rw [hq]; exact mem_singleton_self q
  obtain ⟨hq1, hq2⟩ := mem_sdiff.1 hqm
  obtain ⟨hq0, hqm'⟩ := mem_Ico.1 hq1
  refine ⟨q, hq0, hqm', hq2, fun s hs0 hs1 hne => ?_⟩
  by_contra hs
  have : s ∈ Ico 0 m \ resid (A + B) m := mem_sdiff.2 ⟨mem_Ico.2 ⟨hs0, hs1⟩, hs⟩
  rw [hq] at this
  exact hne (mem_singleton.1 this)

set_option maxHeartbeats 3200000 in
/-- **The partial-coset shape is impossible** (missing-class situation). -/
theorem shape_false (hQL : QuotLemmaHyp) (hD : ((resid (A + B) m).card : ℤ) = m - 1)
    (haE2 : a = E + 2) (hβ : betaR (A + B) m (resid A m) = 0) {k α β : ℤ} (hk2 : 2 ≤ k)
    (hkm : k < m) (hkd : k ∣ m) (hα : α ∈ resid A k) (hβV : β ∈ resid B k)
    (hPf : ∀ x ∈ resid A m, x % k ≠ α → ∀ x', 0 ≤ x' → x' < m → x' % k = x % k → x' ∈ resid A m)
    (hQf : ∀ y ∈ resid B m, y % k ≠ β → ∀ y', 0 ≤ y' → y' < m → y' % k = y % k → y' ∈ resid B m) :
    False := by
  have hm := h.mpos
  have hk : 0 < k := by omega
  obtain ⟨q, hq0, hqm, hqD, hDall⟩ := h.missing hD
  set P := resid A m with hPdef
  set Q := resid B m with hQdef
  set U := resid A k with hU
  set V := resid B k with hV
  have hPU : resid P k = U := resid_resid A hkd
  have hQV : resid Q k = V := resid_resid B hkd
  have hmodk : ∀ t, t % m % k = t % k := fun t => Int.emod_emod_of_dvd t hkd
  have hUb : ∀ x ∈ U, 0 ≤ x ∧ x < k := fun x hx => resid_bd hk hx
  have hVb : ∀ x ∈ V, 0 ≤ x ∧ x < k := fun x hx => resid_bd hk hx
  have h0V : (0 : ℤ) ∈ V := mem_resid.2 ⟨0, h.h0B, by simp⟩
  have h0U : (0 : ℤ) ∈ U := mem_resid.2 ⟨0, h.h0A, by simp⟩
  set hh := m / k with hhdef
  have hmK : m = hh * k := (Int.ediv_mul_cancel hkd).symm
  have hh2 : 2 ≤ hh := by
    by_contra hc'; push Not at hc'
    have : hh * k ≤ 1 * k := mul_le_mul_of_nonneg_right (by omega) hk.le
    omega
  have hhpos : 0 < hh := by omega
  have hk2m : 2 * k ≤ m := by rw [hmK]; nlinarith
  have hDsum : resid (A + B) m = resid (P + Q) m := (resid_add A B m).symm
  have hDsum : resid (A + B) m = resid (P + Q) m := (resid_add A B m).symm
  have hDsum' : resid (A + B) m = resid (Q + P) m := by rw [hDsum, add_comm]
  -- full classes
  have fullP : ∀ X ∈ U, X ≠ α → ∀ x', 0 ≤ x' → x' < m → x' % k = X → x' ∈ P := by
    intro X hX hXa x' h0 h1 hc
    rw [← hPU] at hX
    obtain ⟨x, hx, rfl⟩ := mem_resid.1 hX
    exact hPf x hx hXa x' h0 h1 hc
  have fullQ : ∀ Y ∈ V, Y ≠ β → ∀ y', 0 ≤ y' → y' < m → y' % k = Y → y' ∈ Q := by
    intro Y hY hYb y' h0 h1 hc
    rw [← hQV] at hY
    obtain ⟨y, hy, rfl⟩ := mem_resid.1 hY
    exact hQf y hy hYb y' h0 h1 hc
  have hqne : (q + k) % m ≠ q := by
    intro he
    have e := Int.emod_add_mul_ediv (q + k) m
    rw [he] at e
    rcases le_or_gt ((q + k) / m) 0 with ht | ht
    · nlinarith
    · nlinarith
  -- the class of `q` lies in `W`
  have hqW : q % k ∈ resid (U + V) k := by
    have hr := hDall ((q + k) % m) (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hm) hqne
    rw [show resid (U + V) k = resid (A + B) k from resid_add A B k]
    obtain ⟨t, ht, et⟩ := mem_resid.1 hr
    refine mem_resid.2 ⟨t, ht, ?_⟩
    rw [← hmodk t, et, hmodk, Int.add_emod_right]
  -- only `α + β` represents the class of `q`
  have huq : ∀ X ∈ U, ∀ Y ∈ V, (X + Y) % k = q % k → X = α ∧ Y = β := by
    intro X hX Y hY e
    by_contra hne
    rcases not_and_or.1 hne with hXa | hYb
    · apply hqD; rw [hDsum]
      exact class_full hm hkd (hUb X hX) (fullP X hX hXa)
        (by rw [hQV]; exact hY) (fun y hy => resid_bd hm hy) q hq0 hqm e.symm
    · apply hqD; rw [hDsum']
      exact class_full hm hkd (hVb Y hY) (fullQ Y hY hYb)
        (by rw [hPU]; exact hX) (fun y hy => resid_bd hm hy) q hq0 hqm
        (by rw [add_comm]; exact e.symm)
  obtain ⟨t0, ht0, et0⟩ := mem_resid.1 hqW
  obtain ⟨X0, hX0, Y0, hY0, rfl⟩ := mem_add.1 ht0
  obtain ⟨hXa, hYb⟩ := huq X0 hX0 Y0 hY0 et0
  rw [hXa, hYb] at et0
  -- neither fibre is full
  have notfullP : ¬ ∀ x', 0 ≤ x' → x' < m → x' % k = α → x' ∈ P := by
    intro hf; apply hqD; rw [hDsum]
    have hβQ : β ∈ resid Q k := by rw [hQV]; exact hβV
    exact class_full hm hkd (hUb _ hα) hf hβQ (fun y hy => resid_bd hm hy) q hq0 hqm et0.symm
  have notfullQ : ¬ ∀ y', 0 ≤ y' → y' < m → y' % k = β → y' ∈ Q := by
    intro hf; apply hqD; rw [hDsum']
    have hαP : α ∈ resid P k := by rw [hPU]; exact hα
    have e : q % k = (β + α) % k := by rw [add_comm]; exact et0.symm
    exact class_full hm hkd (hVb _ hβV) hf hαP (fun y hy => resid_bd hm hy) q hq0 hqm e
  -- class sizes
  have cls : ∀ c, 0 ≤ c → c < k → (((Ico 0 m).filter (fun r => r % k = c)).card : ℤ) = hh :=
    fun c h0 h1 => card_class (l := m) hk hhpos (by rw [hmK]; ring) h0 h1
  have fibsum : ∀ (S : Finset ℤ) (Sk : Finset ℤ) (γ : ℤ), (∀ x ∈ S, 0 ≤ x ∧ x < m) →
      resid S k = Sk → γ ∈ Sk →
      (∀ X ∈ Sk, X ≠ γ → ∀ x', 0 ≤ x' → x' < m → x' % k = X → x' ∈ S) →
      (¬ ∀ x', 0 ≤ x' → x' < m → x' % k = γ → x' ∈ S) →
      (S.card : ℤ) ≤ (Sk.card - 1) * hh + hh - 1 ∧ (Sk.card - 1) * hh + 1 ≤ (S.card : ℤ) := by
    intro S Sk γ hSb hSk hγ hfull hnf
    have hsum : S.card = ∑ X ∈ Sk, (S.filter (fun x => x % k = X)).card :=
      card_eq_sum_card_fiberwise (fun x hx => by rw [← hSk]; exact mem_resid.2 ⟨x, hx, rfl⟩)
    have hS : (S.card : ℤ) = ∑ X ∈ Sk, ((S.filter (fun x => x % k = X)).card : ℤ) := by
      exact_mod_cast hsum
    rw [← sum_erase_add _ _ hγ] at hS
    have hrest : ∑ X ∈ Sk.erase γ, ((S.filter (fun x => x % k = X)).card : ℤ) =
        ∑ X ∈ Sk.erase γ, hh := by
      refine sum_congr rfl (fun X hX => ?_)
      obtain ⟨hXg, hX⟩ := mem_erase.1 hX
      have hXb : 0 ≤ X ∧ X < k := by rw [← hSk] at hX; exact resid_bd hk hX
      rw [← cls X hXb.1 hXb.2]
      congr 2; ext r; simp only [mem_filter, mem_Ico]
      constructor
      · rintro ⟨hr, hrc⟩; exact ⟨hSb r hr, hrc⟩
      · rintro ⟨⟨h0, h1⟩, hrc⟩; exact ⟨hfull X hX hXg r h0 h1 hrc, hrc⟩
    have hγb : 0 ≤ γ ∧ γ < k := by rw [← hSk] at hγ; exact resid_bd hk hγ
    have hγle : ((S.filter (fun x => x % k = γ)).card : ℤ) ≤ hh - 1 := by
      have hsub : S.filter (fun x => x % k = γ) ⊆ (Ico 0 m).filter (fun r => r % k = γ) := by
        intro x hx; obtain ⟨h1, h2⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨mem_Ico.2 (hSb x h1), h2⟩
      have hne : S.filter (fun x => x % k = γ) ≠ (Ico 0 m).filter (fun r => r % k = γ) := by
        intro he; apply hnf; intro x' h0 h1 hc
        have : x' ∈ (Ico 0 m).filter (fun r => r % k = γ) := mem_filter.2 ⟨mem_Ico.2 ⟨h0, h1⟩, hc⟩
        rw [← he] at this; exact (mem_filter.1 this).1
      have := card_lt_card (lt_of_le_of_ne hsub hne)
      have := cls γ hγb.1 hγb.2
      omega
    have hγge : 1 ≤ ((S.filter (fun x => x % k = γ)).card : ℤ) := by
      rw [← hSk] at hγ
      obtain ⟨x, hx, ex⟩ := mem_resid.1 hγ
      exact_mod_cast card_pos.2 ⟨x, mem_filter.2 ⟨hx, ex⟩⟩
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem hγ] at hrest
    have h1 : 1 ≤ Sk.card := card_pos.2 ⟨γ, hγ⟩
    push_cast [Nat.cast_sub h1] at hrest
    constructor <;> nlinarith
  obtain ⟨hP1, hP2⟩ := fibsum P U α h.P_bd hPU hα fullP notfullP
  obtain ⟨hQ1, hQ2⟩ := fibsum Q V β h.Q_bd hQV hβV fullQ notfullQ
  -- `|P| + |Q| = m`
  have hcP : (P.card : ℤ) = a := h.cardP
  have hcQ : (Q.card : ℤ) = b - 1 := h.cardQ
  have hcnt := h.count; have hmE := h.hmE
  have hβ' : betaR (A + B) m (resid A m) = 0 := hβ
  have hPQm : (P.card : ℤ) + Q.card = m := by omega
  -- every class meets `D`
  have hWall : resid (U + V) k = Ico 0 k := by
    apply Subset.antisymm
    · intro c hc; exact mem_Ico.2 (resid_bd hk hc)
    · intro c hc
      obtain ⟨hc0, hc1⟩ := mem_Ico.1 hc
      have hr : ∃ r, 0 ≤ r ∧ r < m ∧ r ≠ q ∧ r % k = c := by
        by_cases hcq : c = q
        · exact ⟨c + k, by omega, by omega, by omega, by
            rw [Int.add_emod_right, Int.emod_eq_of_lt hc0 hc1]⟩
        · exact ⟨c, hc0, by omega, hcq, Int.emod_eq_of_lt hc0 hc1⟩
      obtain ⟨r, hr0, hr1, hrq, hrc⟩ := hr
      have hrD := hDall r hr0 hr1 hrq
      rw [show resid (U + V) k = resid (A + B) k from resid_add A B k]
      obtain ⟨t, ht, et⟩ := mem_resid.1 hrD
      exact mem_resid.2 ⟨t, ht, by rw [← hmodk t, et, hrc]⟩
  have hWc : ((resid (U + V) k).card : ℤ) = k := by
    rw [hWall, Int.card_Ico]; simp; omega
  -- `|W| = u + v − 1`
  have huvk : (U.card : ℤ) + V.card - 1 = k := by
    have e : (P.card : ℤ) + Q.card = hh * k := by rw [hPQm, hmK]
    set t := k - (U.card + V.card - 2) with ht
    have h1 : (P.card : ℤ) + Q.card - (U.card + V.card - 2) * hh ≥ 2 := by nlinarith
    have h2 : (P.card : ℤ) + Q.card - (U.card + V.card - 2) * hh ≤ 2 * hh - 2 := by nlinarith
    have h3 : (P.card : ℤ) + Q.card - (U.card + V.card - 2) * hh = t * hh := by
      rw [e, ht]; ring
    rw [h3] at h1 h2
    have ht1 : t = 1 := by
      rcases lt_trichotomy t 1 with hlt | heq | hgt
      · have : t ≤ 0 := by omega
        nlinarith
      · exact heq
      · have : 2 ≤ t := by omega
        nlinarith
    omega
  -- full fibres add into `U`
  have hfull : ∀ X ∈ U, X ≠ α → ∀ Y ∈ V, Y ≠ β → (X + Y) % k ∈ U := by
    intro X hX hXa Y hY hYb
    by_contra hc
    have f1 := fibre_lower A hk hhpos hmK (hUb X hX)
      (fun r h0 h1 hr => fullP X hX hXa r h0 h1 hr)
    have f2 := fibre_lower B hk hhpos hmK (hVb Y hY)
      (fun r h0 h1 hr => fullQ Y hY hYb r h0 h1 hr)
    have hne1 : (A.filter (fun x' => x' % k = X)).Nonempty := card_pos.1 (by omega)
    have hne2 : (B.filter (fun y' => y' % k = Y)).Nonempty := card_pos.1 (by omega)
    have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd hne1 hne2
    have hsub : A.filter (fun x' => x' % k = X) + B.filter (fun y' => y' % k = Y) ⊆
        (A + B).filter (fun t => t % k = (X + Y) % k) := by
      intro z hz
      obtain ⟨x', hx', y', hy', rfl⟩ := mem_add.1 hz
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx'
      obtain ⟨hy1, hy2⟩ := mem_filter.1 hy'
      exact mem_filter.2 ⟨add_mem_add hx1 hy1, by rw [Int.add_emod, hx2, hy2]⟩
    have hT := card_le_card hsub
    have hb := beta_ge (A + B) P {(X + Y) % k} hm hk hkd
      (fun c' hc' => by
        rw [mem_singleton.1 hc']; exact ⟨Int.emod_nonneg _ hk.ne', Int.emod_lt_of_pos _ hk⟩)
      (fun c' hc' s hs e => by
        rw [mem_singleton.1 hc'] at e
        apply hc
        rw [← e, ← hPU]; exact mem_resid.2 ⟨s, hs, rfl⟩)
    rw [sum_singleton] at hb
    rw [← hhdef] at hb
    omega
  have hU2 : 2 ≤ U.card := by
    by_contra hc
    exact h.quot_single hk2 hkd (fun x hx => card_le_one.1 (by show U.card ≤ 1; omega) x hx 0 h0U)
  have hR := hQL k U V hk hUb hVb hU2 (card_pos.2 ⟨0, h0V⟩) h0V (by omega)
    (Or.inr (Or.inr ⟨_, hα, _, hβV, fun X hX Y hY e => huq X hX Y hY (by rw [e, et0]), hfull⟩))
  exact h.noRes hk hkd hR

end WD

end BridgePlan.Finite
