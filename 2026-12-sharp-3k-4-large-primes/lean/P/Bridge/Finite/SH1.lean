import P.Bridge.Finite.TW5
import P.Bridge.Finite.TC13

/-!
# `lem:thshort`: tools

* `orbit`: in `ℤ/m`, `y` is reached from `x` by adding `δ` repeatedly iff `x ≡ y` modulo
  `gcd(δ, m)`; a witness `k < m` exists.
* `beta_ge'`: integers `S ⊆ T` with residues outside `Λ` give `|S| − |S mod n| ≤ β`.
* `ap_height`: the position function on a progression of length `L ≥ 2` with difference prime to
  `n ≥ 2L − 1` is a height modulo `n`.
* `W.TC.kneser`, `W.TC.subP`: as `TC.kneser`, `TC.subP` for the bound `2a − 1 ≤ m`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

set_option linter.unusedSectionVars false

/-- **Orbits of `+δ`.** -/
theorem orbit {m δ x y : ℤ} (hm : 0 < m) (hy : 0 ≤ y ∧ y < m)
    (hxy : (Int.gcd δ m : ℤ) ∣ y - x) : ∃ k : ℕ, (k : ℤ) < m ∧ (x + k * δ) % m = y := by
  obtain ⟨j, hj⟩ := hxy
  have hb := Int.gcd_eq_gcd_ab δ m
  set k0 := j * Int.gcdA δ m
  have hk0 : 0 ≤ k0 % m := Int.emod_nonneg _ (by omega)
  refine ⟨(k0 % m).toNat, by rw [Int.toNat_of_nonneg hk0]; exact Int.emod_lt_of_pos _ hm, ?_⟩
  rw [Int.toNat_of_nonneg hk0]
  have e1 : (x + k0 % m * δ) % m = (x + k0 * δ) % m := by
    rw [Int.add_emod, Int.mul_emod, Int.emod_emod_of_dvd _ (dvd_refl m), ← Int.mul_emod,
      ← Int.add_emod]
  rw [e1]
  have e2 : x + k0 * δ = y + m * (-(j * Int.gcdB δ m)) := by
    simp only [k0]
    have : (y - x) = (Int.gcd δ m : ℤ) * j := hj
    rw [hb] at this
    linear_combination (-1 : ℤ) * this
  rw [e2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hy.1 hy.2]

/-- **The excess counts collisions outside `Λ`.** -/
theorem beta_ge' {T S Λ : Finset ℤ} {n : ℤ} (hS : S ⊆ T) (hout : ∀ t ∈ S, t % n ∉ Λ) :
    (S.card : ℤ) - (S.image (· % n)).card ≤ betaR T n Λ := by
  unfold betaR
  set F := T.filter (fun t => t % n ∉ Λ) with hF
  have hSF : S ⊆ F := fun t ht => mem_filter.2 ⟨hS ht, hout t ht⟩
  have himg : resid T n \ Λ = F.image (· % n) := by
    ext s; simp only [mem_sdiff, mem_resid, mem_image, hF, mem_filter]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hs⟩; exact ⟨t, ⟨ht, hs⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hs⟩, rfl⟩; exact ⟨⟨t, ht, rfl⟩, hs⟩
  rw [himg]
  have hsplit : F = S ∪ (F \ S) := (union_sdiff_of_subset hSF).symm
  have h1 : (F.image (· % n)).card ≤ (S.image (· % n)).card + ((F \ S).image (· % n)).card := by
    conv_lhs => rw [hsplit, image_union]
    exact card_union_le _ _
  have h2 := card_image_le (s := F \ S) (f := (· % n))
  have h3 := card_sdiff_of_subset hSF
  have h4 := card_le_card hSF
  omega

/-- **Progressions carry a height.** -/
theorem ap_height {n b d : ℤ} {L : ℕ} (hn : 0 < n) (hL : 2 ≤ L) (hLn : 2 * (L : ℤ) - 1 ≤ n)
    (hcop : Int.gcd d n = 1) {S : Finset ℤ}
    (hS : ∀ w ∈ S, ∃ i : ℕ, i < L ∧ w % n = (b + i * d) % n)
    (h0 : ∃ w ∈ S, w % n = b % n) (h1 : ∃ w ∈ S, w % n = (b + d) % n) : ResHeight n S S := by
  set e := Int.gcdA d n
  have hde : (d * e) % n = 1 % n := by
    have hb := Int.gcd_eq_gcd_ab d n
    rw [hcop] at hb
    rw [show d * e = 1 + n * (-(Int.gcdB d n)) by push_cast at hb; linarith,
      Int.add_mul_emod_self_left]
  have hn1 : 1 < n := by omega
  have idx : ∀ w (i : ℤ), w % n = (b + i * d) % n → ((w - b) * e) % n = i % n := by
    intro w i hw
    have h1 : w - b ≡ i * d [ZMOD n] := by
      have : w ≡ b + i * d [ZMOD n] := hw
      have := this.sub_right b
      simpa using this
    have h2 : (w - b) * e ≡ i * (d * e) [ZMOD n] := by
      rw [← mul_assoc]; exact h1.mul_right e
    have h3 : i * (d * e) ≡ i * 1 [ZMOD n] := (Int.ModEq.refl i).mul hde
    have := h2.trans h3
    rw [mul_one] at this
    exact this
  set F : ℤ → ℚ := fun w => ((((w - b) * e) % n : ℤ) : ℚ)
  have Fval : ∀ w ∈ S, ∃ i : ℕ, i < L ∧ ((w - b) * e) % n = i ∧ w % n = (b + i * d) % n := by
    intro w hw
    obtain ⟨i, hi, hwi⟩ := hS w hw
    refine ⟨i, hi, ?_, hwi⟩
    rw [idx w i hwi, Int.emod_eq_of_lt (by positivity) (by omega)]
  refine ⟨F, F, fun x hx x' hx' y hy y' hy' exy => ?_, Or.inl ?_⟩
  · obtain ⟨i, hi, fi, ei⟩ := Fval x hx
    obtain ⟨i', hi', fi', ei'⟩ := Fval x' hx'
    obtain ⟨j, hj, fj, ej⟩ := Fval y hy
    obtain ⟨j', hj', fj', ej'⟩ := Fval y' hy'
    simp only [F, fi, fi', fj, fj']
    have hc : ((i : ℤ) + j) * d ≡ ((i' : ℤ) + j') * d [ZMOD n] := by
      have a1 : x + y ≡ (b + i * d) + (b + j * d) [ZMOD n] :=
        Int.ModEq.add (show x ≡ b + i * d [ZMOD n] from ei) (show y ≡ b + j * d [ZMOD n] from ej)
      have a2 : x' + y' ≡ (b + i' * d) + (b + j' * d) [ZMOD n] :=
        Int.ModEq.add (show x' ≡ b + i' * d [ZMOD n] from ei')
          (show y' ≡ b + j' * d [ZMOD n] from ej')
      have a3 : (b + i * d) + (b + j * d) ≡ (b + i' * d) + (b + j' * d) [ZMOD n] :=
        a1.symm.trans ((show x + y ≡ x' + y' [ZMOD n] from exy).trans a2)
      have := a3.add_left (-(2 * b))
      ring_nf at this ⊢
      exact this
    have hc2 : ((i : ℤ) + j) * d * e ≡ ((i' : ℤ) + j') * d * e [ZMOD n] := hc.mul_right e
    have hc3 : (i : ℤ) + j ≡ (i' : ℤ) + j' [ZMOD n] := by
      have t1 : ((i : ℤ) + j) * d * e ≡ ((i : ℤ) + j) * 1 [ZMOD n] := by
        rw [mul_assoc]; exact (Int.ModEq.refl _).mul hde
      have t2 : ((i' : ℤ) + j') * d * e ≡ ((i' : ℤ) + j') * 1 [ZMOD n] := by
        rw [mul_assoc]; exact (Int.ModEq.refl _).mul hde
      have := t1.symm.trans (hc2.trans t2)
      simpa using this
    have hdv := (Int.ModEq.dvd hc3.symm)
    obtain ⟨c, hc⟩ := hdv
    have hc0 : c = 0 := by
      rcases lt_trichotomy c 0 with h' | h' | h'
      · have : n * c ≤ -n := by nlinarith
        omega
      · exact h'
      · have : n ≤ n * c := by nlinarith
        omega
    rw [hc0, mul_zero] at hc
    have h' : (i : ℤ) + j = i' + j' := by omega
    have := congrArg (fun z : ℤ => (z : ℚ)) h'
    push_cast at this ⊢
    linarith
  · obtain ⟨w0, hw0, e0⟩ := h0
    obtain ⟨w1, hw1, e1⟩ := h1
    refine ⟨w0, hw0, w1, hw1, ?_⟩
    have v0 := idx w0 0 (by simpa using e0)
    have v1 := idx w1 1 (by simpa using e1)
    simp only [F, v0, v1, Int.zero_emod, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) hn1]
    norm_num

namespace W.TC

variable {m a : ℤ} {A : Finset ℤ} (h : W.TC m a A)
include h

theorem kneser (hK : KneserRes) : 2 * a - 3 ≤ ((resid (A + A) m).card : ℤ) := by
  have hm0 := h.mpos; have hPc := h.Pcard
  have hap := h.aper hK
  have h0P : (0 : ℤ) ∈ resid A m := (h.memP).2 ⟨h.h0, by have := h.hm2; have := h.ha; omega⟩
  obtain ⟨hk, hk0, hkn, -, hkcl, hkK⟩ := hK m (resid A m) (resid A m) hm0 ⟨0, h0P⟩ ⟨0, h0P⟩
    h.Pb h.Pb
  have e : (resid A m + resid A m).image (· % m) = resid (A + A) m := h.sumD
  rw [e] at hkcl hkK
  have hk1 : hk = 1 := by
    by_contra hk1
    obtain ⟨K, hK'⟩ := hkn
    have hKpos : 0 < K := by
      rcases lt_trichotomy K 0 with h' | h' | h'
      · nlinarith
      · rw [h', mul_zero] at hK'; omega
      · exact h'
    have hnK : m / hk = K := by rw [hK']; exact Int.mul_ediv_cancel_left _ (by omega)
    rw [hnK] at hkcl
    have hKn : K < m := by
      have : 2 ≤ hk := by omega
      rw [hK']; nlinarith
    obtain ⟨s, hs, hs'⟩ := hap K hKpos hKn
    exact hs' (hkcl s hs)
  rw [hk1] at hkK; omega

theorem hgenP : (insert m (resid A m ∪ resid A m)).gcd id = 1 := by
  rw [union_self, h.Pe, insert_erase h.hmA]; exact h.hgcd

theorem subP (g : ℤ) (hg : 2 ≤ g) (hgm : g ∣ m) (hall : ∀ x ∈ resid A m, x % g = 0) :
    False := gen_sub h.hgenP hg hgm (fun x hx => by rw [union_self] at hx; exact hall x hx)

end W.TC

end BridgePlan.Finite
