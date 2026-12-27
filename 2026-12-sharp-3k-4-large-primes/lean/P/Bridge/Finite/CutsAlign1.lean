import P.Bridge.Finite.UqKneser
import P.Bridge.Finite.CutsPair

/-!
# Lemma `w4c:align` from Kemperman's theorem: tools

`FullOut N g U κ`: `U ⊆ [0, N)` is full over every class modulo `g` other than the class of `κ` that it meets.

* `uniq_lift`: a uniquely represented sum `κ_U + κ_V` stays uniquely represented modulo `g` when `U`, `V` are
  full outside the classes of `κ_U`, `κ_V`;
* `crit_quot`: if moreover `V` meets the class of `κ_V` only in `κ_V`, criticality passes to the quotient;
* `two_uniq`: two uniquely represented sums `a₀ + y`, `κ + y` with the same `y` (and `a₀ ≠ κ`) force, by
  Kneser's theorem applied to `X + (V ∖ {y})`, a proper nontrivial subgroup modulo which `a₀ ≡ κ`, `X` is
  full outside the class of `κ`, and `V` is full outside the class of `y`, which it meets only in `y`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

namespace Cuts

open Uq

set_option linter.unusedSectionVars false

/-- `U` is full over the classes modulo `g` that it meets, except the class of `κ`. -/
def FullOut (N g : ℤ) (U : Finset ℤ) (κ : ℤ) : Prop :=
  ∀ x ∈ U, x % g ≠ κ % g → ∀ x', 0 ≤ x' → x' < N → x' % g = x % g → x' ∈ U

theorem emod_bd {N : ℤ} (hN : 0 < N) (t : ℤ) : 0 ≤ t % N ∧ t % N < N :=
  ⟨Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN⟩

theorem sub_mod {g a b c : ℤ} (h : (a + b) % g = c % g) : b % g = (c - a) % g := by
  have := Int.ModEq.sub_right a h
  simpa [Int.ModEq] using this

theorem add_mod_emod {N t x : ℤ} : (x + t % N) % N = (x + t) % N := Int.add_emod_emod x t N

/-- **Unique representation passes to the quotient.** -/
theorem uniq_lift {N g κU κV : ℤ} {U V : Finset ℤ} (hN : 0 < N) (hgN : g ∣ N)
    (huq : UniqRep N U V κU κV) (hU : FullOut N g U κU) (hV : FullOut N g V κV) :
    UniqRep g (resid U g) (resid V g) (κU % g) (κV % g) := by
  intro x' hx' y' hy' e
  obtain ⟨x, hx, rfl⟩ := mem_resid.1 hx'
  obtain ⟨y, hy, rfl⟩ := mem_resid.1 hy'
  have hxy : (x + y) % g = (κU + κV) % g := by rwa [← Int.add_emod, ← Int.add_emod] at e
  by_cases hxk : x % g = κU % g
  · exact ⟨hxk, Int.ModEq.add_left_cancel hxk hxy⟩
  · exfalso
    by_cases hyk : y % g = κV % g
    · exact hxk (Int.ModEq.add_right_cancel hyk hxy)
    · have hy2 := sub_mod (a := x) (b := y) hxy
      have hyt : (κU + κV - x) % N ∈ V := hV y hy hyk _ (emod_bd hN _).1 (emod_bd hN _).2
        (by rw [Int.emod_emod_of_dvd _ hgN, hy2])
      have := huq x hx _ hyt (by rw [add_mod_emod, show x + (κU + κV - x) = κU + κV by ring])
      exact hxk (by rw [this.1])

/-- The preimage of a set of classes, for a set full over them. -/
theorem card_full {N L : ℤ} {X : Finset ℤ} (hN : 0 < N) (hL : 0 < L) (hLN : L ∣ N)
    (hXb : ∀ x ∈ X, 0 ≤ x ∧ x < N) (Wc : Finset ℤ) (hWc : Wc ⊆ resid X L)
    (hfull : ∀ r, 0 ≤ r → r < N → r % L ∈ Wc → r ∈ X) :
    ((X.filter (fun x => x % L ∈ Wc)).card : ℤ) = (N / L) * Wc.card := by
  rw [← card_pre (W := Wc) hN hL hLN (fun w hw => resid_bd hL (hWc hw))]
  congr 2
  ext r
  simp only [mem_filter, mem_Ico]
  constructor
  · rintro ⟨hr, h⟩; exact ⟨hXb r hr, h⟩
  · rintro ⟨⟨h0, h1⟩, h⟩; exact ⟨hfull r h0 h1 h, h⟩

/-- `|X| = (N/L)(|X mod L| − 1) + |X_κ|` for `X` full outside the class of `κ ∈ X`. -/
theorem card_out {N L κ : ℤ} {X : Finset ℤ} (hN : 0 < N) (hL : 0 < L) (hLN : L ∣ N)
    (hXb : ∀ x ∈ X, 0 ≤ x ∧ x < N) (hκ : κ ∈ X) (hf : FullOut N L X κ) :
    (X.card : ℤ) = (N / L) * ((resid X L).card - 1) + (X.filter (fun x => x % L = κ % L)).card := by
  classical
  have hκr : κ % L ∈ resid X L := mem_resid.2 ⟨κ, hκ, rfl⟩
  have h1 := card_full hN hL hLN hXb ((resid X L).erase (κ % L)) (erase_subset _ _) (by
    intro r h0 h1 hr
    obtain ⟨hne, hrr⟩ := mem_erase.1 hr
    obtain ⟨x, hx, hxe⟩ := mem_resid.1 hrr
    exact hf x hx (by rw [hxe]; exact hne) r h0 h1 hxe.symm)
  rw [card_erase_of_mem hκr] at h1
  have e : X.filter (fun x => x % L ∈ (resid X L).erase (κ % L)) = X.filter (fun x => ¬ x % L = κ % L) := by
    ext x; simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, mem_resid.2 ⟨x, h.1, rfl⟩⟩⟩
  rw [e] at h1
  have := card_filter_add_card_filter_not (s := X) (fun x => x % L = κ % L)
  have hpos : 1 ≤ (resid X L).card := card_pos.2 ⟨_, hκr⟩
  push_cast [hpos] at h1
  omega

/-- **Criticality passes to the quotient.** -/
theorem crit_quot {n L κ y : ℤ} {X V : Finset ℤ} (hn : 0 < n) (hL : 0 < L) (hLn : L ∣ n)
    (hXb : ∀ x ∈ X, 0 ≤ x ∧ x < n) (hVb : ∀ v ∈ V, 0 ≤ v ∧ v < n) (hκ : κ ∈ X) (hy : y ∈ V)
    (hfX : FullOut n L X κ) (hfV : FullOut n L V y) (hsing : ∀ v ∈ V, v % L = y % L → v = y)
    (huq : UniqRep n X V κ y) (hcr : ((resid (X + V) n).card : ℤ) + 1 = X.card + V.card) :
    ((resid (resid X L + resid V L) L).card : ℤ) + 1 = (resid X L).card + (resid V L).card := by
  classical
  set M := n / L with hM
  have hM0 : 0 < M := Int.ediv_pos_of_pos_of_dvd hn hL.le hLn
  have cX := card_out hn hL hLn hXb hκ hfX
  have cV := card_out hn hL hLn hVb hy hfV
  have hVy : V.filter (fun v => v % L = y % L) = {y} := by
    ext v; simp only [mem_filter, mem_singleton]
    exact ⟨fun h => hsing v h.1 h.2, fun h => by subst h; exact ⟨hy, rfl⟩⟩
  rw [hVy, card_singleton] at cV
  set D := resid (X + V) n with hD
  have hDb : ∀ d ∈ D, 0 ≤ d ∧ d < n := fun d hd => resid_bd hn hd
  rw [resid_add]
  set S := resid (X + V) L with hS
  have hSD : resid D L = S := by rw [hD, hS, resid_resid _ hLn]
  set c0 := (κ + y) % L with hc0
  have hc0S : c0 ∈ S := mem_resid.2 ⟨κ + y, add_mem_add hκ hy, rfl⟩
  have hUq := uniq_lift hn hLn huq hfX hfV
  -- the classes other than `c0` are full in `D`
  have hfullD : ∀ r, 0 ≤ r → r < n → r % L ∈ S.erase c0 → r ∈ D := by
    intro r h0 h1 hr
    obtain ⟨hne, hrS⟩ := mem_erase.1 hr
    obtain ⟨t, ht, hte⟩ := mem_resid.1 hrS
    obtain ⟨x, hx, v, hv, rfl⟩ := mem_add.1 ht
    by_cases hxk : x % L = κ % L
    · have hvk : v % L ≠ y % L := by
        intro e; apply hne; rw [← hte, hc0, Int.add_emod, hxk, e, ← Int.add_emod]
      have hrv := sub_mod (a := x) (b := v) hte
      have hm : (r - x) % n ∈ V := hfV v hv hvk _ (emod_bd hn _).1 (emod_bd hn _).2
        (by rw [Int.emod_emod_of_dvd _ hLn, hrv])
      refine mem_resid.2 ⟨x + (r - x) % n, add_mem_add hx hm, ?_⟩
      rw [add_mod_emod, show x + (r - x) = r by ring, Int.emod_eq_of_lt h0 h1]
    · have hrx : x % L = (r - v) % L := by
        exact sub_mod (a := v) (b := x) ((congrArg (· % L) (add_comm v x)).trans hte)
      have hm : (r - v) % n ∈ X := hfX x hx hxk _ (emod_bd hn _).1 (emod_bd hn _).2
        (by rw [Int.emod_emod_of_dvd _ hLn, hrx])
      refine mem_resid.2 ⟨(r - v) % n + v, add_mem_add hm hv, ?_⟩
      rw [Int.emod_add_emod, show r - v + v = r by ring, Int.emod_eq_of_lt h0 h1]
  have cD1 := card_full hn hL hLn hDb (S.erase c0) (by rw [hSD]; exact erase_subset _ _) hfullD
  rw [card_erase_of_mem hc0S] at cD1
  -- the class `c0`
  have hDc : D.filter (fun d => ¬ d % L ∈ S.erase c0) =
      (X.filter (fun x => x % L = κ % L)).image (fun x => (x + y) % n) := by
    ext d
    simp only [mem_filter, mem_erase, mem_image]
    constructor
    · rintro ⟨hd, hnot⟩
      obtain ⟨t, ht, rfl⟩ := mem_resid.1 hd
      obtain ⟨x, hx, v, hv, rfl⟩ := mem_add.1 ht
      have hcl : (x + v) % L = c0 := by
        by_contra hc
        exact hnot ⟨by rwa [Int.emod_emod_of_dvd _ hLn], by
          rw [Int.emod_emod_of_dvd _ hLn]; exact mem_resid.2 ⟨x + v, add_mem_add hx hv, rfl⟩⟩
      have := hUq _ (mem_resid.2 ⟨x, hx, rfl⟩) _ (mem_resid.2 ⟨v, hv, rfl⟩)
        (by rw [← Int.add_emod, hcl, hc0, Int.add_emod κ])
      have hvy := hsing v hv this.2
      subst hvy
      exact ⟨x, ⟨hx, this.1⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxk⟩, rfl⟩
      refine ⟨mem_resid.2 ⟨x + y, add_mem_add hx hy, rfl⟩, fun h => h.1 ?_⟩
      rw [Int.emod_emod_of_dvd _ hLn, hc0, Int.add_emod, hxk, ← Int.add_emod]
  have cD2 : ((D.filter (fun d => ¬ d % L ∈ S.erase c0)).card : ℤ) =
      (X.filter (fun x => x % L = κ % L)).card := by
    rw [hDc, card_image_of_injOn]
    intro x hx x' hx' e
    simp only at e
    have h1 := hXb x (mem_filter.1 hx).1; have h2 := hXb x' (mem_filter.1 hx').1
    have hyb := hVb y hy
    rcases emod_spec (t := x + y) hn (by omega) (by omega) with c | c | c <;>
    rcases emod_spec (t := x' + y) hn (by omega) (by omega) with c' | c' | c' <;> omega
  have hsplit := card_filter_add_card_filter_not (s := D) (fun d => d % L ∈ S.erase c0)
  have hSpos : 1 ≤ S.card := card_pos.2 ⟨_, hc0S⟩
  push_cast [hSpos] at cD1
  rw [← hM] at cX cV cD1
  have key : M * ((S.card : ℤ) - ((resid X L).card + (resid V L).card - 1)) = 0 := by
    push_cast at cV
    have hs' : ((D.filter (fun d => d % L ∈ S.erase c0)).card : ℤ) +
        (D.filter (fun d => ¬ d % L ∈ S.erase c0)).card = D.card := by exact_mod_cast hsplit
    linear_combination -cD1 + cX + cV - cD2 + hs' + hcr
  rcases mul_eq_zero.1 key with h | h
  · omega
  · linarith

end Cuts

end BridgePlan.Finite
