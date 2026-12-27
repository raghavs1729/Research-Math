import P.Bridge.Finite2.Runs3.Inverse
import P.Bridge.Finite2.Runs3.RankHeight
import P.Bridge.Finite2.Runs3.Canon

/-!
# Rank witnesses as data

* `mixedOK γ G d`: the mixed differences of `H_d` on the table `G` vanish (kernel-checkable);
* `invTab b c F`: the table `1 - L(j, i)` computed from a sampled table (`invTab_eq`: equals `1 - Lmin`);
* `gap_of_cong`: a sum `S_X j + S_Y l ≡ S_W i + L_W i` lies in a gap of index `≡ i + 1 (mod γ)`.
-/

open Finset

namespace BridgePlan.Finite2

open LowDensity SysB

variable {p : ℕ} [Fact p.Prime]

/-- The mixed differences of `H_d` vanish on a table with `rows` rows and `cols` columns. -/
def mixedOK (γ rows cols : ℕ) (G : Table) (d : List ℤ) : Bool :=
  (List.range rows).all fun j => (List.range cols).all fun l =>
    Hd γ d ((G.getD j []).getD l 0) - Hd γ d ((G.getD j []).getD 0 0) -
      Hd γ d ((G.getD 0 []).getD l 0) + Hd γ d ((G.getD 0 []).getD 0 0) == 0

theorem mixedOK_sound {γ rows cols : ℕ} {G : Table} {Fn : ℤ → ℤ → ℤ} {d : List ℤ}
    (h : mixedOK γ rows cols G d = true) (hr : 0 < rows) (hc : 0 < cols)
    (hG : ∀ j : ℕ, j < rows → ∀ l : ℕ, l < cols → (G.getD j []).getD l 0 = Fn j l) :
    ∀ j : ℕ, j < rows → ∀ l : ℕ, l < cols →
      Hd γ d (Fn j l) = Hd γ d (Fn j 0) + Hd γ d (Fn 0 l) - Hd γ d (Fn 0 0) := by
  intro j hj l hl
  unfold mixedOK at h
  rw [List.all_eq_true] at h
  have := List.all_eq_true.1 (h j (List.mem_range.2 hj)) l (List.mem_range.2 hl)
  simp only [beq_iff_eq] at this
  rw [hG j hj l hl, hG j hj 0 hc, hG 0 hr l hl, hG 0 hr 0 hc] at this
  simp only [Nat.cast_zero] at this
  linarith

/-- The table `T` (rows `j < b`, columns `i < 3`) is `1 - L(j, i)` for the table `F`. -/
def invOK (b c : ℕ) (F T : Table) : Bool :=
  (List.range b).all fun j => (List.range 3).all fun i =>
    let L := 1 - (T.getD j []).getD i 0
    decide (tget b c F j (L - 1) ≤ -(i : ℤ)) && decide (-(i : ℤ) < tget b c F j L)

/-- Entries of a sampled table are its values. -/
theorem entry_of_tget {b c : ℕ} {F : Table} {Fn : ℤ → ℤ → ℤ}
    (hF : ∀ j l : ℤ, tget b c F j l = Fn j l) {j l : ℕ} (hj : j < b) (hl : l < c) :
    (F.getD j []).getD l 0 = Fn j l := by
  have := hF j l
  unfold tget at this
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hl),
    Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hj),
    Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast hl)] at this
  simpa using this

/-- **A sum congruent to the end of a run lies in the next gap** (generic form). -/
theorem gap_of_cong {W X Y : Finset (ZMod p)} {γ α β : ℕ} (RW : RunLift W γ) (RX : RunLift X α)
    (RY : RunLift Y β) (hγ : 0 < γ) (hav : ∀ x ∈ X, ∀ y ∈ Y, x + y ∉ W) {i j l : ℤ}
    (hc : ((RX.S j + RY.S l : ℤ) : ZMod p) = ((RW.S i + RW.L i : ℤ) : ZMod p)) :
    gtab RW RX RY hγ j l % γ = (i + 1) % γ := by
  have hlo := gtab_lo RW RX RY hγ hav j l
  have hhi : RX.S j + RY.S l < RW.S (gtab RW RX RY hγ j l) := (RW.ipos_spec hγ _).2
  set v := gtab RW RX RY hγ j l
  obtain ⟨q, hq⟩ := dvd_of_cast_eq hc
  have hS := RW.perS_mul i q
  have hL := RW.perL_mul i q
  have hi' : i + γ * q = v - 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := RW.gap (i + γ * q)
      have := RW.S_le_iff.2 (show i + γ * q + 1 ≤ v - 1 by omega)
      have := RW.pos (v - 1); omega
    · have := RW.S_le_iff.2 (show v ≤ i + γ * q by omega)
      have := RW.pos (i + γ * q); omega
  rw [show v = i + 1 + γ * q by omega, Int.add_mul_emod_self_left]

end BridgePlan.Finite2
