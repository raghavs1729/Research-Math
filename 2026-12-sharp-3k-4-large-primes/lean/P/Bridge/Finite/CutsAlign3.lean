import P.Bridge.Finite.CutsAlign2

/-!
# Lemma `w4c:align` from Kemperman's theorem

`AlignHyp` is the statement of `Uq.align` (`W4cGkst.lean`)
without its hypothesis `GryKSTHyp`: hypotheses and conclusion verbatim. `alignHyp_proof : KneserRes →
KempermanHyp → AlignHyp`.

Proof. Kemperman's theorem (`KempermanHyp`, with the uniquely represented `κ_U + κ_V`) gives an elementary
pair (then `g = 1`) or a quasi-period `k` with exceptional classes `x₀, y₀`. If `κ_U ≡ x₀` and `κ_V ≡ y₀`,
`g = k`. Both differences are impossible (a second representation). If `κ_U ≢ x₀`, `κ_V ≡ y₀` (`caseB`; the
other case is symmetric): `V` meets the class of `κ_V` only in `κ_V`; in the quotient `ℤ/k` both
`x₀ + κ_V` and `κ_U + κ_V` are uniquely represented, so `two_uniq` gives `g ∣ k` with `x₀ ≡ κ_U (mod g)` and
the images full outside the classes of `κ_U`, `κ_V`; this lifts to `ℤ/N` (the only non-full class of `U`
modulo `k` is that of `x₀`, inside the class of `κ_U` modulo `g`), `crit_quot` gives (ii) and `uniq_lift`
gives (i).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

namespace Cuts

open Uq

set_option linter.unusedSectionVars false

/-- **Lemma `w4c:align`** (residue form), the statement of `Uq.align` without `GryKSTHyp`. -/
def AlignHyp : Prop :=
  ∀ (N κU κV : ℤ) (U V : Finset ℤ), 0 < N →
    (∀ x ∈ U, 0 ≤ x ∧ x < N) → (∀ y ∈ V, 0 ≤ y ∧ y < N) → 2 ≤ U.card →
    2 ≤ V.card → ((resid (U + V) N).card : ℤ) + 1 = U.card + V.card →
    κU ∈ U → κV ∈ V → UniqRep N U V κU κV →
    ∃ g, 1 ≤ g ∧ g < N ∧ g ∣ N ∧
      (∀ x ∈ U, x % g ≠ κU % g → ∀ x', 0 ≤ x' → x' < N → x' % g = x % g → x' ∈ U) ∧
      (∀ y ∈ V, y % g ≠ κV % g → ∀ y', 0 ≤ y' → y' < N → y' % g = y % g → y' ∈ V) ∧
      ((resid (resid U g + resid V g) g).card : ℤ) + 1 = (resid U g).card + (resid V g).card ∧
      UniqRep g (resid U g) (resid V g) (κU % g) (κV % g) ∧
      (g = 1 → ElemPair N U V)

theorem uniq_swap {N x0 y0 : ℤ} {X Y : Finset ℤ} (huq : UniqRep N X Y x0 y0) :
    UniqRep N Y X y0 x0 := fun y hy x hx e => by
  rw [add_comm y, add_comm y0] at e
  exact (huq x hx y hy e).symm

theorem resid_add_comm (X Y : Finset ℤ) (n : ℤ) : resid (X + Y) n = resid (Y + X) n := by
  rw [add_comm]

/-- The conclusion for `g ≥ 2`. -/
def AlignG (N g κU κV : ℤ) (U V : Finset ℤ) : Prop :=
  2 ≤ g ∧ g < N ∧ g ∣ N ∧ FullOut N g U κU ∧ FullOut N g V κV ∧
    ((resid (resid U g + resid V g) g).card : ℤ) + 1 = (resid U g).card + (resid V g).card ∧
    UniqRep g (resid U g) (resid V g) (κU % g) (κV % g)

theorem AlignG.swap {N g κU κV : ℤ} {U V : Finset ℤ} (h : AlignG N g κU κV U V) :
    AlignG N g κV κU V U := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h5, h4, by rw [resid_add_comm]; linarith, uniq_swap h7⟩

/-- **The misaligned case.** -/
theorem caseB (hKn : KneserRes) {N k κU κV x0 y0 : ℤ} {U V : Finset ℤ} (hN : 0 < N)
    (hUb : ∀ x ∈ U, 0 ≤ x ∧ x < N) (hVb : ∀ y ∈ V, 0 ≤ y ∧ y < N) (hV2 : 2 ≤ V.card)
    (hk2 : 2 ≤ k) (hkN : k < N) (hkd : k ∣ N) (hx0 : x0 ∈ U)
    (hfU : FullOut N k U x0) (hfV : FullOut N k V y0)
    (hcrk : ((resid (resid U k + resid V k) k).card : ℤ) + 1 = (resid U k).card + (resid V k).card)
    (hcl : ∀ x ∈ U, ∀ y ∈ V, (x + y) % k = (x0 + y0) % k → x % k = x0 % k ∧ y % k = y0 % k)
    (hκU : κU ∈ U) (hκV : κV ∈ V) (huq : UniqRep N U V κU κV)
    (ha : κU % k ≠ x0 % k) (hb : κV % k = y0 % k) :
    ∃ g, AlignG N g κU κV U V := by
  classical
  have hk0 : 0 < k := by omega
  set U' := resid U k with hU'
  set V' := resid V k with hV'
  have hU'b : ∀ x ∈ U', 0 ≤ x ∧ x < k := fun x hx => resid_bd hk0 hx
  have hV'b : ∀ x ∈ V', 0 ≤ x ∧ x < k := fun x hx => resid_bd hk0 hx
  -- `V` meets the class of `κ_V` only in `κ_V`
  have hsingN : ∀ v ∈ V, v % k = κV % k → v = κV := by
    intro v hv hvk
    have h1 : (κU + κV - v) % k = κU % k := by
      have e2 : (κU + κV - v) % k = (κU + κV - κV) % k :=
        Int.ModEq.sub_left _ hvk
      rw [e2, show κU + κV - κV = κU by ring]
    have hxt : (κU + κV - v) % N ∈ U := hfU κU hκU ha _ (emod_bd hN _).1 (emod_bd hN _).2
      (by rw [Int.emod_emod_of_dvd _ hkd, h1])
    exact (huq _ hxt v hv (by rw [Int.emod_add_emod, show κU + κV - v + v = κU + κV by ring])).2
  -- `V' ∖ {κ_V}` is nonempty
  have hW : (V'.erase (κV % k)).Nonempty := by
    obtain ⟨v, hv, hvne⟩ := exists_mem_ne (show 1 < V.card by omega) κV
    exact ⟨v % k, mem_erase.2 ⟨fun e => hvne (hsingN v hv e), mem_resid.2 ⟨v, hv, rfl⟩⟩⟩
  -- the two unique sums in the quotient
  have hu0 : UniqRep k U' V' (x0 % k) (κV % k) := by
    intro x' hx' y' hy' e
    obtain ⟨x, hx, rfl⟩ := mem_resid.1 hx'
    obtain ⟨v, hv, rfl⟩ := mem_resid.1 hy'
    have e' : (x + v) % k = (x0 + y0) % k := by
      rw [Int.add_emod, e, hb, ← Int.add_emod]
    obtain ⟨h1, h2⟩ := hcl x hx v hv e'
    exact ⟨h1, by rw [h2, hb]⟩
  have hu1 : UniqRep k U' V' (κU % k) (κV % k) := by
    intro x' hx' y' hy' e
    obtain ⟨x, hx, rfl⟩ := mem_resid.1 hx'
    obtain ⟨v, hv, rfl⟩ := mem_resid.1 hy'
    have e' : (x + v) % k = (κU + κV) % k := by rwa [← Int.add_emod, ← Int.add_emod] at e
    by_cases hxk : x % k = x0 % k
    · exfalso
      have hvk : v % k ≠ y0 % k := by
        intro hv0
        apply ha
        rw [← hxk]
        exact (Int.ModEq.add_right_cancel (hv0.trans hb.symm) e').symm
      have hv2 := sub_mod (a := x) (b := v) e'
      have hyt : (κU + κV - x) % N ∈ V := hfV v hv hvk _ (emod_bd hN _).1 (emod_bd hN _).2
        (by rw [Int.emod_emod_of_dvd _ hkd, hv2])
      have := huq x hx _ hyt (by rw [add_mod_emod, show x + (κU + κV - x) = κU + κV by ring])
      exact ha (by rw [← this.1, hxk])
    · have hx2 := sub_mod (a := v) (b := x) ((congrArg (· % k) (add_comm v x)).trans e')
      have hxt : (κU + κV - v) % N ∈ U := hfU x hx hxk _ (emod_bd hN _).1 (emod_bd hN _).2
        (by rw [Int.emod_emod_of_dvd _ hkd, hx2])
      have := huq _ hxt v hv (by rw [Int.emod_add_emod, show κU + κV - v + v = κU + κV by ring])
      refine ⟨?_, by rw [this.2]⟩
      rw [hx2, ← Int.emod_emod_of_dvd (κU + κV - v) hkd, this.1]
  have hx0' : x0 % k ∈ U' := mem_resid.2 ⟨x0, hx0, rfl⟩
  have hκU' : κU % k ∈ U' := mem_resid.2 ⟨κU, hκU, rfl⟩
  have hκV' : κV % k ∈ V' := mem_resid.2 ⟨κV, hκV, rfl⟩
  have hcrk' : ((resid (U' + V') k).card : ℤ) + 1 = U'.card + V'.card := hcrk
  obtain ⟨g, hg2, hgk, hgd, hgcl, hfU', hfV', hsing'⟩ :=
    two_uniq hKn hk0 hU'b hV'b hκV' hx0' hκU' (Ne.symm ha) hu0 hu1 hcrk' hW
  have hg0 : 0 < g := by omega
  have hgN : g ∣ N := dvd_trans hgd hkd
  have mm : ∀ t, (t % k) % g = t % g := fun t => Int.emod_emod_of_dvd _ hgd
  rw [mm, mm] at hgcl
  -- lifting the fullness
  have hFU : FullOut N g U κU := by
    intro x hx hxg x' h0 h1 hx'e
    have hm : x' % k ∈ U' := hfU' (x % k) (mem_resid.2 ⟨x, hx, rfl⟩) (by rw [mm, mm]; exact hxg)
      (x' % k) (emod_bd hk0 _).1 (emod_bd hk0 _).2 (by rw [mm, mm]; exact hx'e)
    obtain ⟨u, hu, hue⟩ := mem_resid.1 hm
    have hux : u % k ≠ x0 % k := by
      intro e; apply hxg; rw [← hx'e, ← mm x', ← hue, e, mm, hgcl]
    exact hfU u hu hux x' h0 h1 hue.symm
  have hFV : FullOut N g V κV := by
    intro y hy hyg y' h0 h1 hy'e
    have hm : y' % k ∈ V' := hfV' (y % k) (mem_resid.2 ⟨y, hy, rfl⟩) (by rw [mm, mm]; exact hyg)
      (y' % k) (emod_bd hk0 _).1 (emod_bd hk0 _).2 (by rw [mm, mm]; exact hy'e)
    obtain ⟨v, hv, hve⟩ := mem_resid.1 hm
    have hvy : v % k ≠ y0 % k := by
      intro e; apply hyg; rw [← hy'e, ← mm y', ← hve, e, ← hb, mm]
    exact hfV v hv hvy y' h0 h1 hve.symm
  have hcrg := crit_quot hk0 hg0 hgd hU'b hV'b hκU' hκV' hfU' hfV' hsing' hu1 hcrk'
  rw [hU', hV', resid_resid _ hgd, resid_resid _ hgd] at hcrg
  exact ⟨g, hg2, by omega, hgN, hFU, hFV, hcrg, uniq_lift hN hgN huq hFU hFV⟩

theorem card_le_of_bd {N : ℤ} {U : Finset ℤ} (hN : 0 < N) (hU : ∀ x ∈ U, 0 ≤ x ∧ x < N) : (U.card : ℤ) ≤ N := by
  have := card_le_card (show U ⊆ Ico 0 N from fun x hx => mem_Ico.2 (hU x hx))
  rw [Int.card_Ico] at this
  omega

theorem resid_one {X : Finset ℤ} (hX : X.Nonempty) : resid X 1 = {0} := by
  ext r
  simp only [mem_resid, Int.emod_one, mem_singleton]
  exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨_, hX.choose_spec, h.symm⟩⟩

/-- **Lemma `w4c:align`** from Kemperman's theorem (and Kneser's). -/
theorem alignHyp_proof (hKn : KneserRes) (hKem : KempermanHyp) : AlignHyp := by
  intro N κU κV U V hN hUb hVb hU2 hV2 hcr hκU hκV huq
  classical
  have hUn : U.Nonempty := ⟨κU, hκU⟩
  have hVn : V.Nonempty := ⟨κV, hκV⟩
  rcases hKem N U V hN hUb hVb hUn hVn hcr (Or.inr ⟨κU, hκU, κV, hκV, huq⟩) with hE |
    ⟨k, hk2, hkN, hkd, x0, hx0, y0, hy0, hfU, hfV, hcrk, hcl⟩
  · have hN2 : 2 ≤ N := le_trans (by exact_mod_cast hU2) (card_le_of_bd hN hUb)
    refine ⟨1, le_refl _, by omega, one_dvd _, ?_, ?_, ?_, ?_, fun _ => hE⟩
    · intro x _ h; exact absurd (by rw [Int.emod_one, Int.emod_one]) h
    · intro x _ h; exact absurd (by rw [Int.emod_one, Int.emod_one]) h
    · rw [resid_one hUn, resid_one hVn, show ({0} : Finset ℤ) + {0} = {0} by simp,
        show resid ({0} : Finset ℤ) 1 = {0} by decide]
      simp
    · intro x hx y hy _
      rw [resid_one hUn, mem_singleton] at hx
      rw [resid_one hVn, mem_singleton] at hy
      rw [hx, hy, Int.emod_one, Int.emod_one]; exact ⟨rfl, rfl⟩
  have hFk : (∃ g, AlignG N g κU κV U V) → ∃ g, 1 ≤ g ∧ g < N ∧ g ∣ N ∧
      (∀ x ∈ U, x % g ≠ κU % g → ∀ x', 0 ≤ x' → x' < N → x' % g = x % g → x' ∈ U) ∧
      (∀ y ∈ V, y % g ≠ κV % g → ∀ y', 0 ≤ y' → y' < N → y' % g = y % g → y' ∈ V) ∧
      ((resid (resid U g + resid V g) g).card : ℤ) + 1 = (resid U g).card + (resid V g).card ∧
      UniqRep g (resid U g) (resid V g) (κU % g) (κV % g) ∧ (g = 1 → ElemPair N U V) := by
    rintro ⟨g, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨g, by omega, h2, h3, h4, h5, h6, h7, fun e => absurd e (by omega)⟩
  apply hFk
  by_cases ha : κU % k = x0 % k
  · by_cases hb : κV % k = y0 % k
    · -- aligned: `g = k`
      have hFU : FullOut N k U κU := by
        intro x hx hxk; rw [ha] at hxk; exact hfU x hx hxk
      have hFV : FullOut N k V κV := by
        intro y hy hyk; rw [hb] at hyk; exact hfV y hy hyk
      exact ⟨k, hk2, hkN, hkd, hFU, hFV, hcrk, uniq_lift hN hkd huq hFU hFV⟩
    · -- symmetric misaligned case
      have hcl' : ∀ y ∈ V, ∀ x ∈ U, (y + x) % k = (y0 + x0) % k → y % k = y0 % k ∧ x % k = x0 % k :=
        fun y hy x hx e => by
          rw [add_comm y, add_comm y0] at e; exact (hcl x hx y hy e).symm
      have hcrk' : ((resid (resid V k + resid U k) k).card : ℤ) + 1 =
          (resid V k).card + (resid U k).card := by rw [resid_add_comm]; linarith
      obtain ⟨g, hg⟩ := caseB hKn hN hVb hUb hU2 hk2 hkN hkd hy0 hfV hfU hcrk' hcl' hκV hκU
        (uniq_swap huq) hb ha
      exact ⟨g, hg.swap⟩
  · by_cases hb : κV % k = y0 % k
    · exact caseB hKn hN hUb hVb hV2 hk2 hkN hkd hx0 hfU hfV hcrk hcl hκU hκV huq ha hb
    · -- both misaligned: a second representation
      exfalso
      have hxt : (κU + k) % N ∈ U := hfU κU hκU ha _ (emod_bd hN _).1 (emod_bd hN _).2
        (by rw [Int.emod_emod_of_dvd _ hkd, Int.add_emod_right])
      have hyt : (κV - k) % N ∈ V := hfV κV hκV hb _ (emod_bd hN _).1 (emod_bd hN _).2
        (by rw [Int.emod_emod_of_dvd _ hkd, Int.sub_emod_right])
      have := huq _ hxt _ hyt (by
        rw [Int.emod_add_emod, add_mod_emod, show κU + k + (κV - k) = κU + κV by ring])
      have hb1 := hUb κU hκU
      rcases emod_spec (t := κU + k) hN (by omega) (by omega) with c | c | c <;> omega

/-- `Uq.align` with `GryKSTHyp` replaced by `KneserRes`, `KempermanHyp` (same binders and conclusion). -/
theorem align_of_kem (hKn : KneserRes) (hKem : KempermanHyp) {N κU κV : ℤ} {U V : Finset ℤ} (hN : 0 < N)
    (hUb : ∀ x ∈ U, 0 ≤ x ∧ x < N) (hVb : ∀ y ∈ V, 0 ≤ y ∧ y < N) (hU2 : 2 ≤ U.card)
    (hV2 : 2 ≤ V.card) (hcr : ((resid (U + V) N).card : ℤ) + 1 = U.card + V.card)
    (hκU : κU ∈ U) (hκV : κV ∈ V) (huq : UniqRep N U V κU κV) :
    ∃ g, 1 ≤ g ∧ g < N ∧ g ∣ N ∧
      (∀ x ∈ U, x % g ≠ κU % g → ∀ x', 0 ≤ x' → x' < N → x' % g = x % g → x' ∈ U) ∧
      (∀ y ∈ V, y % g ≠ κV % g → ∀ y', 0 ≤ y' → y' < N → y' % g = y % g → y' ∈ V) ∧
      ((resid (resid U g + resid V g) g).card : ℤ) + 1 = (resid U g).card + (resid V g).card ∧
      UniqRep g (resid U g) (resid V g) (κU % g) (κV % g) ∧
      (g = 1 → ElemPair N U V) :=
  alignHyp_proof hKn hKem N κU κV U V hN hUb hVb hU2 hV2 hcr hκU hκV huq

end Cuts

end BridgePlan.Finite
