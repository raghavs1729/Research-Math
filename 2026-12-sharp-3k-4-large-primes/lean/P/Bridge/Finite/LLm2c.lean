import P.Bridge.Finite.LLm2b

/-!
# Lemma L, the case `l = m − 2`: no period (w4b l.1245–1259, by a class count)

On `P2` (a period of order `h ≥ 3`, `K = n/h = 2t`) the reduction of `T` modulo `n` loses
`|T| − |S| = b + h + 1` points. Class by class modulo `K`: a class of `V = B mod K` or of
`J = {c ∉ V : c − 1 ∈ V}` loses at least the points of `F = B ∪ (B + 1)` in it (the pairs
`(z, z + n)`), any other class of `S` at least `h − 2` (Cauchy–Davenport on the fibres). So
`ρ₁(B) + (h − 2)(t − 1 − |J|) ≤ h + 1`, while `ρ₁(B) ≥ 4` and `ρ₁(B) ≥ h|J| − 1` (the ends of `B` above
the classes `c − 1`, `c ∈ J`). Hence `t ≤ 2`, so `K = 4`, `V = {0, 3}` and `ρ₄(B) ≤ 2`: few runs.
(This replaces the source's quotient analysis with `t = 4`, `h = 3`.)
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

namespace P2

variable {l m a b p hk K t : ℤ} {A B : Finset ℤ} (h : P2 l m a b p A B hk K t)
include h

theorem Kn : K ∣ m - 3 := ⟨hk, by rw [h.hn]; ring⟩

theorem npos : 0 < m - 3 := by have := h.m2.basics; omega

/-- Points of `B mod n` are points of `B`, except possibly `1`. -/
theorem memB {r : ℤ} (hr : r ∈ resid B (m - 3)) (h0 : 0 ≤ r) (h1 : r < m - 3) (hr1 : r ≠ 1) :
    r ∈ B := by
  obtain ⟨y, hy, e⟩ := mem_resid.1 hr
  have hyb := h.m2.hBb y hy; have := h.m2.basics
  by_cases hyn : y < m - 3
  · rw [Int.emod_eq_of_lt hyb.1 hyn] at e; rw [← e]; exact hy
  · have e' : y % (m - 3) = y - (m - 3) := by
      rw [show y = (y - (m - 3)) + (m - 3) * 1 by ring, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega)]; ring
    rw [e'] at e
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with e1 | e1 | e1 | e1
    · rw [e1]; exact h.m2.ld.h0B
    · exact absurd e1 hr1
    · exact absurd (by rw [show m - 1 = y by omega]; exact hy) h.m2.hm1B
    · rw [e1]; exact h.h3B

theorem Afib {u : ℤ} (hu : u ∈ resid A K) : hk - 1 ≤ ((A.filter (fun x => x % K = u)).card : ℤ) := by
  have hn := h.hn; have hK := h.hK; have hh := h.hh; have hKn := h.Kn; have hnp := h.npos
  set A'' := resid A (m - 3)
  have hcl : ∀ c, 0 ≤ c → c < K → ((A''.filter (fun x => x % K = c)).card : ℤ) ≤ hk := by
    intro c h0 h1
    have := card_class (l := m - 3) hK (show 0 < hk by omega) (by rw [hn]; ring) h0 h1
    rw [← this]
    exact_mod_cast card_le_card (fun x hx => by
      obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨mem_Ico.2 (resid_bd hnp hx1), hx2⟩)
  have hsum : A''.card = ∑ c ∈ resid A K, (A''.filter (fun x => x % K = c)).card := by
    apply card_eq_sum_card_fiberwise
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_resid.1 hx
    exact mem_resid.2 ⟨y, hy, (Int.emod_emod_of_dvd y hKn).symm⟩
  have hub : ∀ c ∈ resid A K, c ≠ u → ((A''.filter (fun x => x % K = c)).card : ℤ) ≤ hk :=
    fun c hc _ => hcl c (resid_bd hK hc).1 (resid_bd hK hc).2
  have hlow : hk - 1 ≤ ((A''.filter (fun x => x % K = u)).card : ℤ) := by
    by_contra hc; push Not at hc
    rw [← sum_erase_add _ _ hu] at hsum
    have hrest : (∑ c ∈ (resid A K).erase u, (A''.filter (fun x => x % K = c)).card : ℤ) ≤
        ((resid A K).erase u).card * hk := by
      have := sum_le_sum (s := (resid A K).erase u)
        (f := fun c => ((A''.filter (fun x => x % K = c)).card : ℤ)) (g := fun _ => hk)
        (fun c hc => hub c (mem_erase.1 hc).2 (mem_erase.1 hc).1)
      simpa using this
    rw [card_erase_of_mem hu] at hrest
    have hA := h.hA''; have hU := h.hU
    have hcast : (A''.card : ℤ) = ∑ c ∈ (resid A K).erase u, ((A''.filter (fun x => x % K = c)).card : ℤ) +
        (A''.filter (fun x => x % K = u)).card := by rw [hsum]; push_cast; ring
    have hU1 : 1 ≤ (resid A K).card := card_pos.2 ⟨u, hu⟩
    push_cast [Nat.cast_sub hU1] at hrest
    rw [hU] at hrest
    nlinarith
  refine hlow.trans ?_
  have hsub : A''.filter (fun x => x % K = u) ⊆ (A.filter (fun x => x % K = u)).image (· % (m - 3)) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    obtain ⟨y, hy, rfl⟩ := mem_resid.1 hx1
    exact mem_image.2 ⟨y, mem_filter.2 ⟨hy, by rwa [Int.emod_emod_of_dvd y hKn] at hx2⟩, rfl⟩
  exact_mod_cast (card_le_card hsub).trans card_image_le

theorem Bfib {v : ℤ} (hv : v ∈ resid B K) : hk ≤ ((B.filter (fun x => x % K = v)).card : ℤ) := by
  have hh := h.hh
  exact fibre_lower B h.hK (by omega) h.hn (resid_bd h.hK hv) (fun r h0 h1 e =>
    h.hBfull r h0 h1 (by rw [e]; exact hv))

theorem Tfib {c : ℤ} (hc : c ∈ resid (A + B) K) :
    2 * hk - 2 ≤ (((A + B).filter (fun s => s % K = c)).card : ℤ) := by
  obtain ⟨s, hs, rfl⟩ := mem_resid.1 hc
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hs
  have h1 := h.Afib (u := x % K) (mem_resid.2 ⟨x, hx, rfl⟩)
  have h2 := h.Bfib (v := y % K) (mem_resid.2 ⟨y, hy, rfl⟩)
  have hh := h.hh
  have hne1 : (A.filter (fun x' => x' % K = x % K)).Nonempty := card_pos.1 (by omega)
  have hne2 : (B.filter (fun y' => y' % K = y % K)).Nonempty := card_pos.1 (by omega)
  have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd hne1 hne2
  have hsub : A.filter (fun x' => x' % K = x % K) + B.filter (fun y' => y' % K = y % K) ⊆
      (A + B).filter (fun s => s % K = (x + y) % K) := by
    intro z hz
    obtain ⟨x', hx', y', hy', rfl⟩ := mem_add.1 hz
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx'
    obtain ⟨hy1, hy2⟩ := mem_filter.1 hy'
    exact mem_filter.2 ⟨add_mem_add hx1 hy1, by rw [Int.add_emod, hx2, hy2, ← Int.add_emod]⟩
  have := card_le_card hsub
  omega

theorem resid_fib (c : ℤ) : resid ((A + B).filter (fun s => s % K = c)) (m - 3) =
    (resid (A + B) (m - 3)).filter (fun z => z % K = c) := by
  have hKn := h.Kn
  ext z; simp only [mem_resid, mem_filter]
  constructor
  · rintro ⟨s, ⟨hs, hsc⟩, rfl⟩
    exact ⟨⟨s, hs, rfl⟩, by rw [Int.emod_emod_of_dvd s hKn, hsc]⟩
  · rintro ⟨⟨s, hs, rfl⟩, hz⟩
    exact ⟨s, ⟨hs, by rwa [Int.emod_emod_of_dvd s hKn] at hz⟩, rfl⟩

theorem resid_fib_le {c : ℤ} (h0 : 0 ≤ c) (h1 : c < K) :
    ((resid ((A + B).filter (fun s => s % K = c)) (m - 3)).card : ℤ) ≤ hk := by
  have hh := h.hh; have hnp := h.npos
  rw [h.resid_fib, ← card_class (l := m - 3) h.hK (show 0 < hk by omega) (by rw [h.hn]; ring) h0 h1]
  exact_mod_cast card_le_card (fun x hx => by
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨mem_Ico.2 (resid_bd hnp hx1), hx2⟩)

/-- The class decomposition of the loss. -/
theorem loss_sum : ((A + B).card : ℤ) - (resid (A + B) (m - 3)).card =
    ∑ c ∈ Ico 0 K, ((((A + B).filter (fun s => s % K = c)).card : ℤ) -
      (resid ((A + B).filter (fun s => s % K = c)) (m - 3)).card) := by
  have hK := h.hK; have hnp := h.npos
  have e1 : (A + B).card = ∑ c ∈ Ico 0 K, ((A + B).filter (fun s => s % K = c)).card :=
    card_eq_sum_card_fiberwise (fun s _ => mem_Ico.2 ⟨Int.emod_nonneg _ (by omega),
      Int.emod_lt_of_pos _ hK⟩)
  have e2 : (resid (A + B) (m - 3)).card =
      ∑ c ∈ Ico 0 K, ((resid (A + B) (m - 3)).filter (fun z => z % K = c)).card :=
    card_eq_sum_card_fiberwise (fun s _ => mem_Ico.2 ⟨Int.emod_nonneg _ (by omega),
      Int.emod_lt_of_pos _ hK⟩)
  rw [sum_sub_distrib, e1, e2]
  push_cast
  simp only [h.resid_fib]

/-- The pairs `(z, z + n)`, `z ∈ F`, class by class. -/
theorem F_loss (c : ℤ) : (((B ∪ B.image (· + 1)).filter (fun z => z % K = c)).card : ℤ) ≤
    (((A + B).filter (fun s => s % K = c)).card : ℤ) -
      (resid ((A + B).filter (fun s => s % K = c)) (m - 3)).card := by
  have hm := h.m2.basics; have hnp := h.npos; have hKn := h.Kn
  have hl := h.m2.hl
  have key := shift_loss ((A + B).filter (fun s => s % K = c))
    ((B ∪ B.image (· + 1)).filter (fun z => z % K = c)) (m - 3) hnp
    (fun z hz => by
      obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
      refine mem_filter.2 ⟨?_, hz2⟩
      rcases mem_union.1 hz1 with hz | hz
      · simpa using h.m2.ld.mem_T h.m2.ld.h0A hz
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 hz; rw [show y + 1 = 1 + y by ring]
        exact h.m2.ld.mem_T h.m2.A1 hy)
    (fun z hz => by
      obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
      refine mem_filter.2 ⟨?_, ?_⟩
      · rcases mem_union.1 hz1 with hz | hz
        · rw [show z + (m - 3) = (m - 3) + z by ring]; exact h.m2.ld.mem_T h.m2.An hz
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
          rw [show y + 1 + (m - 3) = l + y by omega]; exact h.m2.ld.mem_T h.m2.ld.hlA hy
      · obtain ⟨j, hj⟩ := hKn
        rw [hj, Int.add_mul_emod_self_left, hz2])
  omega

end P2

end BridgePlan.Finite
