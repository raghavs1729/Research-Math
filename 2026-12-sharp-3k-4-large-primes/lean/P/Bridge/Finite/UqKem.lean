import P.Bridge.Finite.UqSetup

/-!
# UNEQUAL: position heights on subsets, fibre lower bounds, the second Kemperman step

* `pos_res'`: positions along a progression of length `L₁`, `L₂` with `L₁ + L₂ ≤ n` (as `pos_res`, with
  the lengths of containing progressions).
* `elem_sub`: an elementary pair `(U', V')` (critical, non-full, not of type (IV)) gives a height on any
  `U ⊆ U'`, `V ⊆ V'` with `|U| ≥ 2` that still generates (positions "restricted to `P, Q`").
* `UD.fA_ge`, `UD.fQ_ge`: a fibre misses only the points of a given set.
* `UD.second`: the "second Kemperman step" of the proof of `prop:unequal`: for a critical pair of images
  modulo `k` with a uniquely represented sum and non-full sum, a quasi-period `k₂` of the images is
  aligned with the given classes on at least one side; the quotient-lemma step modulo `k₂` then needs
  only a fibre count, supplied by the caller.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

namespace Uq

set_option linter.unusedSectionVars false

theorem pos_res' {X Y : Finset ℤ} {n d d' sX sY L1 L2 : ℤ} (hn : 0 < n) (hd' : d * d' ≡ 1 [ZMOD n])
    (hXi : ∀ x ∈ X, ((sX - x) * d') % n < L1) (hYi : ∀ y ∈ Y, ((sY - y) * d') % n < L2)
    (hc : L1 + L2 ≤ n) (hX2 : 2 ≤ X.card) (hXb : ∀ x ∈ X, 0 ≤ x ∧ x < n) :
    ResHeight n X Y := by
  refine ⟨fun x => ((((sX - x) * d') % n : ℤ) : ℚ), fun y => ((((sY - y) * d') % n : ℤ) : ℚ),
    ?_, ?_⟩
  · intro x hx x' hx' y hy y' hy' e
    have hxy : x + y ≡ x' + y' [ZMOD n] := e
    have h1 : ((sX - x) * d') % n + ((sY - y) * d') % n ≡ (sX + sY - (x + y)) * d' [ZMOD n] := by
      have := (Int.mod_modEq ((sX - x) * d') n).add (Int.mod_modEq ((sY - y) * d') n)
      rw [show (sX - x) * d' + (sY - y) * d' = (sX + sY - (x + y)) * d' by ring] at this
      exact this
    have h2 : ((sX - x') * d') % n + ((sY - y') * d') % n ≡ (sX + sY - (x' + y')) * d' [ZMOD n] := by
      have := (Int.mod_modEq ((sX - x') * d') n).add (Int.mod_modEq ((sY - y') * d') n)
      rw [show (sX - x') * d' + (sY - y') * d' = (sX + sY - (x' + y')) * d' by ring] at this
      exact this
    have h3 : (sX + sY - (x + y)) * d' ≡ (sX + sY - (x' + y')) * d' [ZMOD n] :=
      (Int.ModEq.sub_left _ hxy).mul_right _
    have h4 := (h1.trans h3).trans h2.symm
    have b1 := hXi x hx; have b2 := hYi y hy; have b3 := hXi x' hx'; have b4 := hYi y' hy'
    have p1 := Int.emod_nonneg ((sX - x) * d') hn.ne'
    have p2 := Int.emod_nonneg ((sY - y) * d') hn.ne'
    have p3 := Int.emod_nonneg ((sX - x') * d') hn.ne'
    have p4 := Int.emod_nonneg ((sY - y') * d') hn.ne'
    have := eq_of_dvd_of_bounds (m := n) (by omega) (by omega) (by omega) (by omega)
      (Int.ModEq.dvd h4.symm)
    simp only
    exact_mod_cast this
  · left
    obtain ⟨x, hx, x', hx', hne⟩ := one_lt_card.1 (show 1 < X.card by omega)
    refine ⟨x, hx, x', hx', fun e => hne ?_⟩
    have e' : ((sX - x) * d') % n = ((sX - x') * d') % n := by simp only at e; exact_mod_cast e
    have h1 : (sX - x) * d' * d ≡ (sX - x') * d' * d [ZMOD n] := Int.ModEq.mul_right d e'
    have h2 : sX - x ≡ sX - x' [ZMOD n] := by
      have a1 : (sX - x) * d' * d ≡ (sX - x) * 1 [ZMOD n] := by
        rw [show (sX - x) * d' * d = (sX - x) * (d * d') by ring]; exact hd'.mul_left _
      have a2 : (sX - x') * d' * d ≡ (sX - x') * 1 [ZMOD n] := by
        rw [show (sX - x') * d' * d = (sX - x') * (d * d') by ring]; exact hd'.mul_left _
      simpa using (a1.symm.trans h1).trans a2
    have := Int.ModEq.dvd h2
    have hxb := hXb x hx; have hxb' := hXb x' hx'
    exact eq_of_dvd_of_bounds hxb.1 hxb.2 hxb'.1 hxb'.2 (by
      rw [show sX - x' - (sX - x) = x - x' by ring] at this; exact this)

/-- **Elementary pairs give heights on sub-pairs.** -/
theorem elem_sub {U V U' V' : Finset ℤ} {N : ℤ} (hN : 0 < N) (hU'b : ∀ x ∈ U', 0 ≤ x ∧ x < N)
    (hV'b : ∀ x ∈ V', 0 ≤ x ∧ x < N) (hUU : U ⊆ U') (hVV : V ⊆ V') (h0U : (0 : ℤ) ∈ U)
    (h0V : (0 : ℤ) ∈ V) (hU2 : 2 ≤ U.card) (hU'2 : 2 ≤ U'.card) (hV'2 : 2 ≤ V'.card)
    (hsub : ∀ g, 2 ≤ g → g ∣ N → (∀ x ∈ U ∪ V, x % g = 0) → False)
    (hcrit : ((resid (U' + V') N).card : ℤ) + 1 = U'.card + V'.card)
    (hfull : ((resid (U' + V') N).card : ℤ) < N)
    (hIV : ¬ (((resid (U' + V') N).card : ℤ) + 1 = N ∧
      ∀ x ∈ U', ∀ y ∈ V', ∃ x' ∈ U', ∃ y' ∈ V', x' ≠ x ∧ (x' + y') % N = (x + y) % N))
    (hE : ElemPair N U' V') : ResHeight N U V := by
  rcases hE with h1 | h1 | ⟨g, g', d, hP1, hP2, -⟩ | h1 | h1
  · omega
  · omega
  · have hmem : ∀ (X : Finset ℤ) (g : ℤ), X = (range X.card).image (fun i : ℕ => (g + i * d) % N) →
        ∀ e ∈ cends X N d, e = (g + ((X.card - 1 : ℕ) : ℤ) * d) % N := by
      intro X g hX e he
      obtain ⟨he1, he2⟩ := mem_filter.1 he
      rw [hX] at he1
      obtain ⟨i, hi, rfl⟩ := mem_image.1 he1
      rw [mem_range] at hi
      by_contra hne
      have hi' : i + 1 < X.card := by
        by_contra hc'; apply hne; congr 3; omega
      apply he2
      rw [hX]
      refine mem_image.2 ⟨i + 1, mem_range.2 hi', ?_⟩
      have e1 : (g + (i : ℤ) * d) % N + d ≡ g + (i : ℤ) * d + d [ZMOD N] :=
        (Int.mod_modEq _ N).add_right d
      show (g + ((i + 1 : ℕ) : ℤ) * d) % N = ((g + (i : ℤ) * d) % N + d) % N
      rw [show ((g + (i : ℤ) * d) % N + d) % N = (g + (i : ℤ) * d + d) % N from e1]
      push_cast; ring_nf
    by_cases hg : Int.gcd d N = 1
    · set d' := Int.gcdA d N
      have hd' : d * d' ≡ 1 [ZMOD N] := by
        have hb := Int.gcd_eq_gcd_ab d N
        rw [hg] at hb
        show (d * d') % N = 1 % N
        rw [show d * d' = 1 + N * (-(Int.gcdB d N)) by push_cast at hb; linarith,
          Int.add_mul_emod_self_left]
      exact pos_res' hN hd' (L1 := U'.card) (L2 := V'.card)
        (fun x hx => ap_index hN hU'b hg hd' (hmem _ g hP1) (hUU hx))
        (fun y hy => ap_index hN hV'b hg hd' (hmem _ g' hP2) (hVV hy)) (by omega) hU2
        (fun x hx => hU'b x (hUU hx))
    · exfalso
      set g0 : ℤ := (Int.gcd d N : ℤ)
      have hg0d : g0 ∣ d := Int.gcd_dvd_left d N
      have hg0n : g0 ∣ N := Int.gcd_dvd_right d N
      have hg0 : 2 ≤ g0 := by
        have h1 : Int.gcd d N ≠ 0 := by intro h0; rw [Int.gcd_eq_zero_iff] at h0; omega
        have : (Int.gcd d N : ℤ) ≠ 1 := by exact_mod_cast hg
        omega
      have hcls : ∀ (X : Finset ℤ) (g : ℤ), X = (range X.card).image (fun i : ℕ => (g + i * d) % N) →
          ∀ x ∈ X, ∀ x' ∈ X, x % g0 = x' % g0 := by
        intro X g hX x hx x' hx'
        have key : ∀ y ∈ X, y % g0 = g % g0 := by
          intro y hy
          rw [hX] at hy
          obtain ⟨i, -, rfl⟩ := mem_image.1 hy
          rw [Int.emod_emod_of_dvd _ hg0n]
          obtain ⟨u, hu⟩ := hg0d
          rw [hu, show g + (i : ℤ) * (g0 * u) = g + g0 * (i * u) by ring, Int.add_mul_emod_self_left]
        rw [key x hx, key x' hx']
      exact hsub g0 hg0 hg0n (fun x hx => by
        rcases mem_union.1 hx with hx | hx
        · rw [hcls _ g hP1 x (hUU hx) 0 (hUU h0U)]; simp
        · rw [hcls _ g' hP2 x (hVV hx) 0 (hVV h0V)]; simp)
  · omega
  · exact (hIV h1).elim

theorem not_IV_of_uniq {U V : Finset ℤ} {N α β : ℤ} (hα : α ∈ U) (hβ : β ∈ V)
    (huq : UniqRep N U V α β) :
    ¬ (((resid (U + V) N).card : ℤ) + 1 = N ∧
      ∀ x ∈ U, ∀ y ∈ V, ∃ x' ∈ U, ∃ y' ∈ V, x' ≠ x ∧ (x' + y') % N = (x + y) % N) := by
  rintro ⟨-, h4⟩
  obtain ⟨x', hx', y', hy', hne, e⟩ := h4 α hα β hβ
  exact hne (huq x' hx' y' hy' e).1

theorem emod_add_mod {x y m k : ℤ} (hkm : k ∣ m) : (x % m + y % m) % k = (x + y) % k := by
  rw [Int.add_emod, Int.emod_emod_of_dvd _ hkm, Int.emod_emod_of_dvd _ hkm, ← Int.add_emod]

theorem resid_self {U : Finset ℤ} {N : ℤ} (hU : ∀ x ∈ U, 0 ≤ x ∧ x < N) : resid U N = U := by
  ext s; rw [mem_resid]
  constructor
  · rintro ⟨x, hx, rfl⟩; rw [Int.emod_eq_of_lt (hU x hx).1 (hU x hx).2]; exact hx
  · intro hs; exact ⟨s, hs, Int.emod_eq_of_lt (hU s hs).1 (hU s hs).2⟩

namespace UD

variable {m l a b : ℤ} {A B : Finset ℤ} (h : UD m l a b A B)
include h

/-- Generation modulo a divisor. -/
theorem gen_mod {k : ℤ} (hk : 0 < k) (hkm : k ∣ m) :
    ∀ g, 2 ≤ g → g ∣ k → (∀ x ∈ resid A k ∪ resid B k, x % g = 0) → False := by
  intro g hg hgk hall
  have hall' : ∀ x ∈ A ∪ B, g ∣ x := by
    intro x hx
    apply Int.dvd_of_emod_eq_zero
    rcases mem_union.1 hx with hx | hx
    · have := hall (x % k) (mem_union_left _ (mem_resid.2 ⟨x, hx, rfl⟩))
      rwa [Int.emod_emod_of_dvd _ hgk] at this
    · have := hall (x % k) (mem_union_right _ (mem_resid.2 ⟨x, hx, rfl⟩))
      rwa [Int.emod_emod_of_dvd _ hgk] at this
  have : g ∣ (A ∪ B).gcd id := Finset.dvd_gcd (fun x hx => hall' x hx)
  rw [h.hgcd] at this
  have := Int.le_of_dvd one_pos this; omega

/-- A fibre of `A` missing only points of `E`. -/
theorem fA_ge {K X : ℤ} (hK : 0 < K) (hKm : K ∣ m) (hX0 : 0 ≤ X) (hX1 : X < K) (E : Finset ℤ)
    (hE : ∀ r, 0 ≤ r → r < m → r % K = X → r ∉ A → r ∈ E) :
    m / K - E.card ≤ ((A.filter (fun x => x % K = X)).card : ℤ) := by
  have hcl := card_class (l := m) hK (Int.ediv_pos_of_pos_of_dvd h.mpos hK.le hKm)
    (Int.mul_ediv_cancel' hKm).symm hX0 hX1
  have hsub : (Ico 0 m).filter (fun r => r % K = X) ⊆ A.filter (fun x => x % K = X) ∪ E := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
    obtain ⟨h0, h1⟩ := mem_Ico.1 hr1
    by_cases hrA : r ∈ A
    · exact mem_union_left _ (mem_filter.2 ⟨hrA, hr2⟩)
    · exact mem_union_right _ (hE r h0 h1 hr2 hrA)
  have := card_le_card hsub
  have := card_union_le (A.filter (fun x => x % K = X)) E
  omega

/-- A fibre of `Q` missing only points of `E`. -/
theorem fQ_ge {K Y : ℤ} (hK : 0 < K) (hKm : K ∣ m) (hY0 : 0 ≤ Y) (hY1 : Y < K) (E : Finset ℤ)
    (hE : ∀ r, 0 ≤ r → r < m → r % K = Y → r ∉ resid B m → r ∈ E) :
    m / K - E.card ≤ (((resid B m).filter (fun y => y % K = Y)).card : ℤ) := by
  have hcl := card_class (l := m) hK (Int.ediv_pos_of_pos_of_dvd h.mpos hK.le hKm)
    (Int.mul_ediv_cancel' hKm).symm hY0 hY1
  have hsub : (Ico 0 m).filter (fun r => r % K = Y) ⊆
      (resid B m).filter (fun y => y % K = Y) ∪ E := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := mem_filter.1 hr
    obtain ⟨h0, h1⟩ := mem_Ico.1 hr1
    by_cases hrB : r ∈ resid B m
    · exact mem_union_left _ (mem_filter.2 ⟨hrB, hr2⟩)
    · exact mem_union_right _ (hE r h0 h1 hr2 hrB)
  have := card_le_card hsub
  have := card_union_le ((resid B m).filter (fun y => y % K = Y)) E
  omega

/-- A height on an elementary pair of images modulo `k` (critical, non-full, uniquely represented). -/
theorem elem_false {k α β : ℤ} (hk2 : 2 ≤ k) (hkm : k ∣ m)
    (hcrit : ((resid (resid A k + resid B k) k).card : ℤ) + 1 = (resid A k).card + (resid B k).card)
    (hnf : ((resid (resid A k + resid B k) k).card : ℤ) < k)
    (hα : α ∈ resid A k) (hβ : β ∈ resid B k) (huq : UniqRep k (resid A k) (resid B k) α β)
    (hE : ElemPair k (resid A k) (resid B k)) : False := by
  have hk : 0 < k := by omega
  have h2 := h.two_pts hk2 hkm
  exact h.noheight hk hkm (elem_gen hk (fun x hx => resid_bd hk hx) (fun x hx => resid_bd hk hx)
    (mem_resid.2 ⟨0, h.h0A, by simp⟩) (mem_resid.2 ⟨0, h.h0B, by simp⟩) h2.1 h2.2
    (h.gen_mod hk hkm) hcrit hnf (not_IV_of_uniq hα hβ huq) hE)

/-- **The second Kemperman step.** -/
theorem second (hKem : KempermanHyp) (hQL : QuotLemmaHyp) {k α β : ℤ} (hk2 : 2 ≤ k) (hkm : k ∣ m)
    (hcrit : ((resid (resid A k + resid B k) k).card : ℤ) + 1 = (resid A k).card + (resid B k).card)
    (hnf : ((resid (resid A k + resid B k) k).card : ℤ) < k)
    (hα : α ∈ resid A k) (hβ : β ∈ resid B k) (huq : UniqRep k (resid A k) (resid B k) α β)
    (hcount : ∀ k2 lU lV, 2 ≤ k2 → k2 < k → k2 ∣ k → (α % k2 = lU ∨ β % k2 = lV) →
      (∀ X ∈ resid A k2, X ≠ lU → ∀ x', 0 ≤ x' → x' < k → x' % k2 = X → x' ∈ resid A k) →
      (∀ Y ∈ resid B k2, Y ≠ lV → ∀ y', 0 ≤ y' → y' < k → y' % k2 = Y → y' ∈ resid B k) →
      ∀ X ∈ resid A k2, X ≠ lU → ∀ Y ∈ resid B k2, Y ≠ lV →
        m / k2 + 1 + betaR (A + B) m A <
          ((A.filter (fun z => z % k2 = X)).card : ℤ) +
            ((resid B m).filter (fun z => z % k2 = Y)).card) : False := by
  have hk : 0 < k := by omega
  have hUb : ∀ x ∈ resid A k, 0 ≤ x ∧ x < k := fun x hx => resid_bd hk hx
  have hVb : ∀ x ∈ resid B k, 0 ≤ x ∧ x < k := fun x hx => resid_bd hk hx
  have hcrit' : ((resid (resid A k + resid B k) k).card : ℤ) + 1 =
      (resid A k).card + (resid B k).card := hcrit
  rcases hKem k (resid A k) (resid B k) hk hUb hVb ⟨α, hα⟩ ⟨β, hβ⟩ hcrit'
      (Or.inr ⟨α, hα, β, hβ, huq⟩) with hE | ⟨k2, hk22, hk2k, hk2d, x0', hx0', y0', hy0', fU, fV,
        hcr2, huq2⟩
  · exact h.elem_false hk2 hkm hcrit hnf hα hβ huq hE
  have hk2 : 0 < k2 := by omega
  have hk2m : k2 ∣ m := dvd_trans hk2d hkm
  -- alignment on one side
  obtain ⟨x0, hx0, hx0e⟩ := mem_resid.1 hα
  obtain ⟨y0, hy0, hy0e⟩ := mem_resid.1 hβ
  have halign : α % k2 = x0' % k2 ∨ β % k2 = y0' % k2 := by
    have hx0m : x0 % m ∈ resid A m := mem_resid.2 ⟨x0, hx0, rfl⟩
    have hy0m : y0 % m ∈ resid B m := mem_resid.2 ⟨y0, hy0, rfl⟩
    have := not_both (A := A) (B := B) (n := m) (K := k) (x0' := x0') (y0' := y0') hk hkm hk2 hk2k
      hk2d hx0m hy0m (by
        intro x hx y hy e
        obtain ⟨x1, hx1, rfl⟩ := mem_resid.1 hx
        obtain ⟨y1, hy1, rfl⟩ := mem_resid.1 hy
        rw [emod_add_mod hkm, emod_add_mod hkm] at e
        have e' : (x1 % k + y1 % k) % k = (α + β) % k := by
          rw [← Int.add_emod, e, Int.add_emod, hx0e, hy0e]
        obtain ⟨e1, e2⟩ := huq (x1 % k) (mem_resid.2 ⟨x1, hx1, rfl⟩) (y1 % k)
          (mem_resid.2 ⟨y1, hy1, rfl⟩) e'
        refine ⟨?_, ?_⟩
        · rw [Int.emod_emod_of_dvd _ hkm, Int.emod_emod_of_dvd _ hkm, e1, ← hx0e]
        · rw [Int.emod_emod_of_dvd _ hkm, Int.emod_emod_of_dvd _ hkm, e2, ← hy0e])
      fU fV
    rw [Int.emod_emod_of_dvd _ hk2m, Int.emod_emod_of_dvd _ hk2m] at this
    rwa [← hx0e, ← hy0e, Int.emod_emod_of_dvd _ hk2d, Int.emod_emod_of_dvd _ hk2d]
  -- the step modulo `k₂`
  have hrA : resid (resid A k) k2 = resid A k2 := resid_resid A hk2d
  have hrB : resid (resid B k) k2 = resid B k2 := resid_resid B hk2d
  refine h.engine hQL (K := k2) (α := x0' % k2) (β := y0' % k2) hk22 hk2m ?_
    (by rw [← hrA]; exact mem_resid.2 ⟨x0', hx0', rfl⟩)
    (by rw [← hrB]; exact mem_resid.2 ⟨y0', hy0', rfl⟩) ?_ ?_
  · rw [← hrA, ← hrB]; exact hcr2
  · have := huqK (A := resid A k) (B := resid B k) (n := k) (K := k2) hk2d (by
      rw [resid_self hUb, resid_self hVb]; exact huq2)
    rwa [hrA, hrB] at this
  · intro X hX hXa Y hY hYb
    refine hcount k2 _ _ hk22 hk2k hk2d halign ?_ ?_ X hX hXa Y hY hYb
    · intro X' hX' hX'a x' hx'0 hx'1 hx'e
      rw [← hrA] at hX'
      obtain ⟨x, hx, rfl⟩ := mem_resid.1 hX'
      exact fU x hx hX'a x' hx'0 hx'1 hx'e
    · intro Y' hY' hY'b y' hy'0 hy'1 hy'e
      rw [← hrB] at hY'
      obtain ⟨y, hy, rfl⟩ := mem_resid.1 hY'
      exact fV y hy hY'b y' hy'0 hy'1 hy'e

end UD

end Uq

end BridgePlan.Finite
