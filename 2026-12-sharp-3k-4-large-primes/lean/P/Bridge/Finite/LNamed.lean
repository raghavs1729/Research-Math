import P.Bridge.Finite.LCount

/-!
# Named hypotheses for Lemma L and Prop E0: Kemperman's structure theorem, the quotient lemma

Residue form: sets of residues modulo `n` are finite sets of integers in `[0, n)`; quotients of `ℤ/n`
are `ℤ/k`, `k ∣ n`, through `x ↦ x % k`.

* `KempermanHyp`: Kemperman's structure theorem (Lev, arXiv math/0508179, Theorem C; Grynkiewicz,
  KST pp. 5–6), weakened to the properties used: a critical pair whose sum is aperiodic or has a
  uniquely represented element is elementary (types I–IV, each stated through the property used),
  or has a proper quasi-period `ℤ/k` (`2 ≤ k < n`) with critical quotient and a uniquely represented
  quotient class. Checked by brute force for `n ≤ 10` (all pairs).
* `QuotLemmaHyp`: the quotient lemma `lem:w4b-ql` (WRAP); checked by brute force for `n ≤ 9`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

/-- `x + y` is the only representation of its class in `P + Q` (modulo `n`). -/
def UniqRep (n : ℤ) (P Q : Finset ℤ) (x y : ℤ) : Prop :=
  ∀ x' ∈ P, ∀ y' ∈ Q, (x' + y') % n = (x + y) % n → x' = x ∧ y' = y

/-- `S ⊆ ℤ/n` is aperiodic. -/
def Aper (n : ℤ) (S : Finset ℤ) : Prop := ∀ g, 0 < g → g < n → ∃ s ∈ S, (s + g) % n ∉ S

/-- Elementary pairs in `ℤ/n` (Kemperman's types I–IV, through the properties used). -/
def ElemPair (n : ℤ) (P Q : Finset ℤ) : Prop :=
  P.card = 1 ∨ Q.card = 1 ∨
  (∃ g g' d : ℤ, P = (range P.card).image (fun i : ℕ => (g + i * d) % n) ∧
      Q = (range Q.card).image (fun j : ℕ => (g' + j * d) % n) ∧
      ((P.card + Q.card : ℕ) : ℤ) - 1 ≤ n / (Int.gcd d n : ℤ)) ∨
  ((resid (P + Q) n).card : ℤ) = n ∨
  (((resid (P + Q) n).card : ℤ) + 1 = n ∧
    ∀ x ∈ P, ∀ y ∈ Q, ∃ x' ∈ P, ∃ y' ∈ Q, x' ≠ x ∧ (x' + y') % n = (x + y) % n)

/-- **Kemperman's structure theorem** (residue form, weakened). -/
def KempermanHyp : Prop :=
  ∀ (n : ℤ) (P Q : Finset ℤ), 0 < n → (∀ x ∈ P, 0 ≤ x ∧ x < n) → (∀ y ∈ Q, 0 ≤ y ∧ y < n) →
    P.Nonempty → Q.Nonempty → ((resid (P + Q) n).card : ℤ) + 1 = P.card + Q.card →
    (Aper n (resid (P + Q) n) ∨ ∃ x ∈ P, ∃ y ∈ Q, UniqRep n P Q x y) →
    ElemPair n P Q ∨
    ∃ k : ℤ, 2 ≤ k ∧ k < n ∧ k ∣ n ∧ ∃ x0 ∈ P, ∃ y0 ∈ Q,
      (∀ x ∈ P, x % k ≠ x0 % k → ∀ x', 0 ≤ x' → x' < n → x' % k = x % k → x' ∈ P) ∧
      (∀ y ∈ Q, y % k ≠ y0 % k → ∀ y', 0 ≤ y' → y' < n → y' % k = y % k → y' ∈ Q) ∧
      ((resid (resid P k + resid Q k) k).card : ℤ) + 1 = (resid P k).card + (resid Q k).card ∧
      (∀ x ∈ P, ∀ y ∈ Q, (x + y) % k = (x0 + y0) % k → x % k = x0 % k ∧ y % k = y0 % k)

/-- A nonconstant rational additive height on residue sets modulo `n`. -/
def ResHeight (n : ℤ) (U V : Finset ℤ) : Prop :=
  ∃ f g : ℤ → ℚ,
    (∀ x ∈ U, ∀ x' ∈ U, ∀ y ∈ V, ∀ y' ∈ V, (x + y) % n = (x' + y') % n →
      f x + g y = f x' + g y') ∧
    ((∃ x ∈ U, ∃ x' ∈ U, f x ≠ f x') ∨ (∃ y ∈ V, ∃ y' ∈ V, g y ≠ g y'))

/-- **The quotient lemma** (w4b `lem:w4b-ql`), residue form. -/
def QuotLemmaHyp : Prop :=
  ∀ (n : ℤ) (U V : Finset ℤ), 0 < n → (∀ x ∈ U, 0 ≤ x ∧ x < n) → (∀ y ∈ V, 0 ≤ y ∧ y < n) →
    2 ≤ U.card → 1 ≤ V.card → (0 : ℤ) ∈ V →
    ((resid (U + V) n).card : ℤ) + 1 = U.card + V.card →
    (V.card ≤ 2 ∨ (∃ α ∈ U, ∀ x ∈ U, x ≠ α → ∀ y ∈ V, (x + y) % n ∈ U) ∨
      (∃ α ∈ U, ∃ β ∈ V, UniqRep n U V α β ∧
        ∀ x ∈ U, x ≠ α → ∀ y ∈ V, y ≠ β → (x + y) % n ∈ U)) →
    ResHeight n U V

/-- A residue height modulo `k` on the reductions pulls back to the integer pair. -/
theorem hasHeightMod_of_res {A B : Finset ℤ} {k : ℕ} (hk : 0 < k)
    (h : ResHeight k (resid A k) (resid B k)) : HasHeightMod A B k := by
  obtain ⟨f, g, hfg, hnc⟩ := h
  haveI : NeZero k := ⟨by omega⟩
  have hval : ∀ x : ℤ, (((x : ZMod k).val : ℕ) : ℤ) = x % k := fun x => by
    rw [ZMod.val_intCast]
  refine ⟨fun z => f (z.val : ℤ), fun z => g (z.val : ℤ), ?_, ?_⟩
  · intro x hx x' hx' y hy y' hy' e
    simp only [hval]
    apply hfg _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hx') _ (mem_image_of_mem _ hy) _
      (mem_image_of_mem _ hy')
    have := (ZMod.intCast_eq_intCast_iff' _ _ k).1 e
    rw [← Int.add_emod, ← Int.add_emod]; exact this
  · rcases hnc with ⟨x, hx, x', hx', hne⟩ | ⟨y, hy, y', hy', hne⟩
    · left
      obtain ⟨x0, hx0, rfl⟩ := mem_image.1 hx
      obtain ⟨x1, hx1, rfl⟩ := mem_image.1 hx'
      exact ⟨x0, hx0, x1, hx1, by simp only [hval]; exact hne⟩
    · right
      obtain ⟨y0, hy0, rfl⟩ := mem_image.1 hy
      obtain ⟨y1, hy1, rfl⟩ := mem_image.1 hy'
      exact ⟨y0, hy0, y1, hy1, by simp only [hval]; exact hne⟩

end BridgePlan.Finite
