import P.Bridge.HalfTurnStatements
import P.Bridge.Windows.AmbChar

/-!
# Transfer of windows (w5 Lemma "transfer of windows", Lemma "inputs at four" (a), (b);
LARGEPRIMES l.495–496, 558–567)

* `diamLE_of_arc` (finite): residues `x` with `k x / p mod 1` in a closed arc of length `ℓ` lie in a
  progression of difference `k⁻¹` and diameter `⌊ℓ p⌋`.
* `eventually_diamLE_of_window`: if a character puts a trace in a closed window of length `ℓ`, the finite
  sides eventually lie in progressions of diameter `⌊(ℓ + 2η) p⌋` for every `η > 0`.
* `no_pair_trace_windows`: two traces in windows of total length `< 1` contradict `PairDiam`
  (G Prop 2.11 (c), 1.5(c), `diam_pair` of block B1, all pairs).
* `no_three_trace_windows`: three traces in windows of length `1/2` contradict `¬ HalfTurn F`
  (2.0, `no_halfTurn` of block B3).

The two inputs from other blocks are explicit hypotheses (`PairDiam F`, `¬ HalfTurn F`), not axioms.
-/

open Filter Topology Set

namespace BridgePlan.Windows

local notation "𝕋" => UnitAddCircle

/-- **Finite step.** A set of residues whose images `k x / p mod 1` lie in a closed arc of length `ℓ`
has `k⁻¹`-diameter at most `⌊ℓ p⌋`. -/
theorem diamLE_of_arc {p : ℕ} [Fact p.Prime] (k : ZMod p) (hk : k ≠ 0) (X : Finset (ZMod p))
    (c ℓ : ℝ) (_hℓ : 0 ≤ ℓ)
    (h : ∀ x ∈ X, ZMod.toAddCircle (k * x) ∈ ((↑) : ℝ → 𝕋) '' Icc c (c + ℓ)) :
    DiamLE k⁻¹ X ⌊ℓ * p⌋₊ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set A0 : ℤ := ⌈c * p⌉ with hA0
  refine ⟨k⁻¹ * (A0 : ZMod p), ⌊ℓ * p⌋₊ + 1, by push_cast; linarith, ?_⟩
  intro x hx
  obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := h x hx
  rw [ZMod.toAddCircle_apply] at hs
  set v : ℕ := (k * x).val with hv
  -- `v / p - s` is an integer `z`
  have h0 : (((v : ℝ) / p - s : ℝ) : 𝕋) = 0 := by rw [AddCircle.coe_sub, hs, sub_self]
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 h0
  have hz' : (z : ℝ) = (v : ℝ) / p - s := by simpa using hz
  set w : ℤ := (v : ℤ) - z * p with hw
  have hwr : (w : ℝ) = s * p := by
    rw [hw]; push_cast; rw [hz']; field_simp; ring
  set t : ℤ := w - A0 with ht
  have ht0 : 0 ≤ t := by
    have : A0 ≤ w := by
      rw [hA0, Int.ceil_le, hwr]; exact mul_le_mul_of_nonneg_right hs1 hp.le
    omega
  have htr : (t : ℝ) ≤ ℓ * p := by
    have h1 : c * p ≤ (A0 : ℝ) := Int.le_ceil _
    have h2 : s * p ≤ (c + ℓ) * p := mul_le_mul_of_nonneg_right hs2 hp.le
    rw [ht]; push_cast; rw [hwr]; nlinarith
  have htn : t.toNat ≤ ⌊ℓ * p⌋₊ := by
    apply Nat.le_floor
    have : ((t.toNat : ℤ) : ℝ) = (t : ℝ) := by rw [Int.toNat_of_nonneg ht0]
    push_cast at this ⊢
    rw [this]; exact htr
  simp only [Finset.mem_image, Finset.mem_range]
  refine ⟨t.toNat, Nat.lt_succ_of_le htn, ?_⟩
  -- `k x = A0 + t` in `ZMod p`
  have hkx : k * x = (A0 : ZMod p) + (t.toNat : ZMod p) := by
    have e1 : ((t.toNat : ℕ) : ZMod p) = ((t : ℤ) : ZMod p) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg ht0]
    rw [e1, ht, Int.cast_sub, add_sub_cancel, hw, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, ZMod.natCast_self, mul_zero, sub_zero, hv, ZMod.natCast_zmod_val]
  have : x = k⁻¹ * (k * x) := by rw [← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  rw [this, hkx]
  ring

variable {F : FailSeq}

/-- **Transfer of a trace window to the grids.** -/
theorem eventually_diamLE_of_window (hG : GoodLimit F) (χ : ContinuousAddMonoidHom Amb 𝕋)
    (k : (n : ℕ) → ZMod (F.p n)) (hk : ∀ᶠ n in Uf, k n ≠ 0)
    (hreal : ∀ᶠ n in Uf, ∀ x : ZMod (F.p n),
      χ (hG.L.φ n x) = (letI := F.fact n; ZMod.toAddCircle (k n * x)))
    (i : Fin 3) (c ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hK : χ '' hG.Cr.K i ⊆ ((↑) : ℝ → 𝕋) '' Icc c (c + ℓ)) :
    ∀ η > 0, ∀ᶠ n in Uf, DiamLE (k n)⁻¹ (F.X i n) ⌊(ℓ + 2 * η) * F.p n⌋₊ := by
  intro η hη
  set U : Set Amb := χ ⁻¹' (((↑) : ℝ → 𝕋) '' Ioo (c - η) (c + ℓ + η)) with hU
  have hUo : IsOpen U :=
    (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (1 : ℝ)) _ isOpen_Ioo).preimage
      χ.continuous
  have hKU : hG.Cr.K i ⊆ U := by
    intro y hy
    obtain ⟨s, ⟨h1, h2⟩, hs⟩ := hK ⟨y, hy, rfl⟩
    exact ⟨s, ⟨by linarith, by linarith⟩, hs⟩
  filter_upwards [hG.Cr.traceIn i U hUo hKU, hk, hreal] with n hn hkn hrn
  let _ := F.fact n
  apply diamLE_of_arc (k n) hkn (F.X i n) (c - η) (ℓ + 2 * η) (by linarith)
  intro x hx
  have hmem : hG.L.φ n x ∈ U := hn ⟨x, hx, rfl⟩
  rw [hU, mem_preimage, hrn x] at hmem
  obtain ⟨s, ⟨h1, h2⟩, hs⟩ := hmem
  exact ⟨s, ⟨h1.le, by linarith⟩, hs⟩

/-- Every two sides have common-direction diameters totalling at least `p` (1.5(c); it is
`diam_pair` of block B1 for the pair `(B, C)`, and the other pairs by symmetry of `Extremal`). -/
def PairDiam (F : FailSeq) : Prop :=
  ∀ n (i j : Fin 3), i ≠ j → ∀ d : ZMod (F.p n), d ≠ 0 → ∀ a b : ℕ,
    @DiamLE (F.p n) d (F.X i n) a → @DiamLE (F.p n) d (F.X j n) b → F.p n ≤ a + b

/-- **Two trace windows of total length `< 1` are impossible** (w5 Lemma fourinputs (a), normalized). -/
theorem no_pair_trace_windows (hG : GoodLimit F) (hPD : PairDiam F) (χ : Character hG.L.G)
    (i j : Fin 3) (hij : i ≠ j) (c₁ c₂ ℓ₁ ℓ₂ : ℝ) (h₁ : 0 ≤ ℓ₁) (h₂ : 0 ≤ ℓ₂) (hsum : ℓ₁ + ℓ₂ < 1)
    (hKi : χ.χ '' hG.Cr.K i ⊆ ((↑) : ℝ → 𝕋) '' Icc c₁ (c₁ + ℓ₁))
    (hKj : χ.χ '' hG.Cr.K j ⊆ ((↑) : ℝ → 𝕋) '' Icc c₂ (c₂ + ℓ₂)) : False := by
  obtain ⟨k, hk, hreal⟩ := character_transfer hG χ
  set η := (1 - ℓ₁ - ℓ₂) / 8 with hη
  have hηpos : 0 < η := by rw [hη]; linarith
  have e1 := eventually_diamLE_of_window hG χ.χ k hk hreal i c₁ ℓ₁ h₁ hKi η hηpos
  have e2 := eventually_diamLE_of_window hG χ.χ k hk hreal j c₂ ℓ₂ h₂ hKj η hηpos
  obtain ⟨n, hn1, hn2, hkn⟩ := (e1.and (e2.and hk)).exists
  let _ := F.fact n
  have := hPD n i j hij (k n)⁻¹ (inv_ne_zero hkn) _ _ hn1 hn2
  have hp : (0 : ℝ) < F.p n := by exact_mod_cast (Fact.out : (F.p n).Prime).pos
  have hle : (F.p n : ℝ) ≤ ⌊(ℓ₁ + 2 * η) * F.p n⌋₊ + ⌊(ℓ₂ + 2 * η) * F.p n⌋₊ := by
    exact_mod_cast this
  have f1 := Nat.floor_le (show 0 ≤ (ℓ₁ + 2 * η) * (F.p n : ℝ) by positivity)
  have f2 := Nat.floor_le (show 0 ≤ (ℓ₂ + 2 * η) * (F.p n : ℝ) by positivity)
  have : (ℓ₁ + 2 * η) * F.p n + (ℓ₂ + 2 * η) * F.p n < F.p n := by
    have : ℓ₁ + 2 * η + (ℓ₂ + 2 * η) < 1 := by rw [hη]; linarith
    nlinarith
  linarith

/-- **Three trace windows of length `1/2` are impossible** (w5 Lemma fourinputs (b), normalized). -/
theorem no_three_trace_windows (hG : GoodLimit F) (hHT : ¬ HalfTurn F) (χ : Character hG.L.G)
    (h : ∀ i : Fin 3, InWindow (χ.χ '' hG.Cr.K i) (1 / 2)) : False := by
  obtain ⟨k, hk, hreal⟩ := character_transfer hG χ
  apply hHT
  refine ⟨fun n => (k n)⁻¹, hk.mono fun n hn => by let _ := F.fact n; exact inv_ne_zero hn, fun ε hε => ?_⟩
  have hall : ∀ i : Fin 3, ∀ᶠ n in Uf,
      DiamLE (k n)⁻¹ (F.X i n) ⌊((1 : ℝ) / 2 + 2 * (ε / 2)) * F.p n⌋₊ := by
    intro i
    obtain ⟨c, hc⟩ := h i
    exact eventually_diamLE_of_window hG χ.χ k hk hreal i c (1 / 2) (by norm_num) hc (ε / 2)
      (by linarith)
  have := Filter.eventually_all.2 hall
  filter_upwards [this] with n hn i
  have e : (1 : ℝ) / 2 + 2 * (ε / 2) = 1 / 2 + ε := by ring
  rw [← e]
  exact hn i

end BridgePlan.Windows
