import P.Bridge.Finite.UqBig3

/-!
# w4c: Kemperman's structure theorem in Grynkiewicz's form (`w4c:gkst`), and the alignment lemma

`GryKSTHyp`: the forward implication of Kemperman's Structure Theorem as stated by Grynkiewicz,
*A step beyond Kemperman's structure theorem*, Mathematika 55 (2009), 67–114; preprint arXiv:0710.1041v1,
p. 5 ("Kemperman Structure Theorem (KST)"), definitions pp. 3–4; for the group `G = ℤ/nℤ`, in residue form
(subsets of `ℤ/n` are subsets of `[0, n)`), for pairs with `0 ∈ A ∩ B` (where the sets `N₁^b` of p. 4 are
defined). All four conditions (i)–(iv) and all four types (I)–(IV) are stated as published; the parenthetical
consequences recorded with the types are left out (they are not hypotheses).

Encoding: a nontrivial subgroup `H_a` of `ℤ/n` is `kℤ/nℤ` with `k ∣ n`, `1 ≤ k < n` (order `n/k`);
`φ_a(X) = resid X k`; `ν_x(A, B) = (x − A) ∩ B = nuS n A B x`; condition (i), `|ν_c(φ_a A, φ_a B)| = 1` with
`c = φ_a(A₀) + φ_a(B₀)`, is "`(a₀ mod k, b₀ mod k)` is the only representation of `c`" (it is one of them);
`N₁^b(A, B)` is the set of `x ∈ (A + B) ∖ A` with `ν_x(A, B) = {b}`; the order of `d` in `ℤ/n` is
`n / gcd(d, n)`.

`AlignHyp` (Lemma `w4c:align`, residue form) is the statement `w4cConf_proof` uses; `align` /
`alignHyp_of_gkst` derive it from `GryKSTHyp` after translating `U, V` so that both contain `0` (only the
last clause of type (IV), `|ν_c(A₀, B₀)| ≠ 1` for all `c`, is used there). Type (IV) reads
`B₀ = g₀ − ((g₁ + H_a) ∖ A₀)` (complement of `A₀` in the coset; an earlier version of this file had
`B₀ = g₀ − A₀`, which is false: counterexample `Cuts.gryKST_false`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.Finite

namespace Uq

set_option linter.unusedSectionVars false

/-- `ν_x(A, B) = (x − A) ∩ B` in `ℤ/n` (residue form). -/
def nuS (n : ℤ) (A B : Finset ℤ) (x : ℤ) : Finset ℤ := B.filter (fun y => (x - y) % n ∈ A)

/-- **Kemperman's Structure Theorem, Grynkiewicz's form** (arXiv:0710.1041v1, p. 5), forward
implication, `G = ℤ/nℤ`, `0 ∈ A ∩ B`. -/
def GryKSTHyp : Prop :=
  ∀ (n : ℤ) (A B : Finset ℤ), 0 < n → (∀ x ∈ A, 0 ≤ x ∧ x < n) → (∀ y ∈ B, 0 ≤ y ∧ y < n) →
    (0 : ℤ) ∈ A → (0 : ℤ) ∈ B →
    ((resid (A + B) n).card : ℤ) + 1 = A.card + B.card →
    (¬ Aper n (resid (A + B) n) → ∃ c, 0 ≤ c ∧ c < n ∧ (nuS n A B c).card = 1) →
    ∃ (k : ℤ) (A1 A0 B1 B0 : Finset ℤ), 1 ≤ k ∧ k < n ∧ k ∣ n ∧
      A1 ∪ A0 = A ∧ Disjoint A1 A0 ∧ B1 ∪ B0 = B ∧ Disjoint B1 B0 ∧ A0.Nonempty ∧ B0.Nonempty ∧
      (∀ x ∈ A1, ∀ x', 0 ≤ x' → x' < n → x' % k = x % k → x' ∈ A1) ∧
      (∀ y ∈ B1, ∀ y', 0 ≤ y' → y' < n → y' % k = y % k → y' ∈ B1) ∧
      (∀ x ∈ A0, ∀ x' ∈ A0, x % k = x' % k) ∧ (∀ y ∈ B0, ∀ y' ∈ B0, y % k = y' % k) ∧
      -- (i)
      (∀ a0 ∈ A0, ∀ b0 ∈ B0, UniqRep k (resid A k) (resid B k) (a0 % k) (b0 % k)) ∧
      -- (ii)
      ((resid (resid A k + resid B k) k).card : ℤ) + 1 = (resid A k).card + (resid B k).card ∧
      -- (iii)
      (∀ b ∈ B1, ∀ x ∈ resid (A + B) n, x ∉ A → nuS n A B x ≠ {b}) ∧
      (∀ a ∈ A1, ∀ x ∈ resid (B + A) n, x ∉ B → nuS n B A x ≠ {a}) ∧
      -- (iv): types (I), (II), (III), (IV)
      (A0.card = 1 ∨ B0.card = 1 ∨
       (∃ d g1 g2 : ℤ, d % n ≠ 0 ∧ A0 = (range A0.card).image (fun i : ℕ => (g1 + i * d) % n) ∧
          B0 = (range B0.card).image (fun j : ℕ => (g2 + j * d) % n) ∧
          ((A0.card + B0.card : ℕ) : ℤ) - 1 ≤ n / (Int.gcd d n : ℤ) ∧ 2 ≤ A0.card ∧ 2 ≤ B0.card) ∨
       (((A0.card + B0.card : ℕ) : ℤ) = n / k + 1 ∧ ∃ g0, 0 ≤ g0 ∧ g0 < n ∧
          (nuS n A0 B0 g0).card = 1 ∧ ∀ g, 0 ≤ g → g < n → (nuS n A0 B0 g).card = 1 → g = g0) ∨
       (Aper n A0 ∧ ∃ g0 g1 : ℤ, g1 ∈ A0 ∧
          B0 = ((Ico 0 n).filter (fun x => x % k = g1 % k ∧ x ∉ A0)).image (fun x => (g0 - x) % n) ∧
          ∀ c, 0 ≤ c → c < n → (nuS n A0 B0 c).card ≠ 1))

/-! ### Translation in `ℤ/N` -/

/-- `X − t` in `ℤ/N`. -/
def sh (N t : ℤ) (X : Finset ℤ) : Finset ℤ := X.image (fun x => (x - t) % N)

theorem sh_bd {N t : ℤ} {X : Finset ℤ} (hN : 0 < N) : ∀ r ∈ sh N t X, 0 ≤ r ∧ r < N := by
  intro r hr
  obtain ⟨x, -, rfl⟩ := mem_image.1 hr
  exact ⟨Int.emod_nonneg _ hN.ne', Int.emod_lt_of_pos _ hN⟩

theorem mem_sh {N t r : ℤ} {X : Finset ℤ} (hN : 0 < N) (hX : ∀ x ∈ X, 0 ≤ x ∧ x < N)
    (hr0 : 0 ≤ r) (hr1 : r < N) : r ∈ sh N t X ↔ (r + t) % N ∈ X := by
  constructor
  · intro hr
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hr
    rw [Int.emod_add_emod, sub_add_cancel, Int.emod_eq_of_lt (hX x hx).1 (hX x hx).2]
    exact hx
  · intro hr
    refine mem_image.2 ⟨_, hr, ?_⟩
    rw [Int.emod_sub_emod, add_sub_cancel_right, Int.emod_eq_of_lt hr0 hr1]

theorem card_sh {N t : ℤ} {X : Finset ℤ} (hX : ∀ x ∈ X, 0 ≤ x ∧ x < N) :
    (sh N t X).card = X.card := by
  apply card_image_of_injOn
  intro x hx y hy e
  simp only at e
  have h1 : (x - t) % N + t ≡ x [ZMOD N] := by
    have := (Int.mod_modEq (x - t) N).add_right t; rwa [sub_add_cancel] at this
  have h2 : (y - t) % N + t ≡ y [ZMOD N] := by
    have := (Int.mod_modEq (y - t) N).add_right t; rwa [sub_add_cancel] at this
  rw [e] at h1
  have h3 := h1.symm.trans h2
  have hx' := hX x hx; have hy' := hX y hy
  rwa [Int.ModEq, Int.emod_eq_of_lt hx'.1 hx'.2, Int.emod_eq_of_lt hy'.1 hy'.2] at h3

theorem sh_sh {N t : ℤ} {X : Finset ℤ} (hN : 0 < N) (hX : ∀ x ∈ X, 0 ≤ x ∧ x < N) :
    sh N (-t) (sh N t X) = X := by
  ext r
  constructor
  · intro hr
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hr
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    rw [Int.emod_sub_emod, sub_neg_eq_add, sub_add_cancel, Int.emod_eq_of_lt (hX x hx).1 (hX x hx).2]
    exact hx
  · intro hr
    have hr' := hX r hr
    refine (mem_sh hN (sh_bd hN) hr'.1 hr'.2).2 ?_
    rw [show r + -t = r - t by ring]
    exact mem_image.2 ⟨r, hr, rfl⟩

theorem resid_sh_add {N s t : ℤ} {X Y : Finset ℤ} :
    resid (sh N s X + sh N t Y) N = sh N (s + t) (resid (X + Y) N) := by
  ext r
  simp only [resid, sh, mem_image, mem_add]
  constructor
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨x + y, ⟨x, hx, y, hy, rfl⟩, rfl⟩, ?_⟩
    rw [Int.emod_sub_emod, ← Int.add_emod]; congr 1; ring
  · rintro ⟨_, ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
    rw [Int.emod_sub_emod, ← Int.add_emod]; congr 1; ring

theorem resid_sh {N g t : ℤ} {X : Finset ℤ} (hgN : g ∣ N) :
    resid (sh N t X) g = sh g t (resid X g) := by
  ext r
  simp only [resid, sh, mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [Int.emod_emod_of_dvd _ hgN, Int.emod_sub_emod]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [Int.emod_emod_of_dvd _ hgN, Int.emod_sub_emod]⟩

theorem uniq_sh {N s t x0 y0 : ℤ} {X Y : Finset ℤ} (hN : 0 < N) (hX : ∀ x ∈ X, 0 ≤ x ∧ x < N)
    (hY : ∀ y ∈ Y, 0 ≤ y ∧ y < N) (hx0 : x0 ∈ X) (hy0 : y0 ∈ Y) (huq : UniqRep N X Y x0 y0) :
    UniqRep N (sh N s X) (sh N t Y) ((x0 - s) % N) ((y0 - t) % N) := by
  intro x hx y hy e
  obtain ⟨x1, hx1, rfl⟩ := mem_image.1 hx
  obtain ⟨y1, hy1, rfl⟩ := mem_image.1 hy
  have e' : (x1 + y1) % N = (x0 + y0) % N := by
    have h1 : (x1 - s) % N + (y1 - t) % N ≡ x1 + y1 - (s + t) [ZMOD N] := by
      have := (Int.mod_modEq (x1 - s) N).add (Int.mod_modEq (y1 - t) N)
      rwa [show x1 - s + (y1 - t) = x1 + y1 - (s + t) by ring] at this
    have h2 : (x0 - s) % N + (y0 - t) % N ≡ x0 + y0 - (s + t) [ZMOD N] := by
      have := (Int.mod_modEq (x0 - s) N).add (Int.mod_modEq (y0 - t) N)
      rwa [show x0 - s + (y0 - t) = x0 + y0 - (s + t) by ring] at this
    have h3 : x1 + y1 - (s + t) ≡ x0 + y0 - (s + t) [ZMOD N] := (h1.symm.trans e).trans h2
    have := h3.add_right (s + t)
    simpa [Int.ModEq] using this
  obtain ⟨rfl, rfl⟩ := huq x1 hx1 y1 hy1 e'
  exact ⟨rfl, rfl⟩

theorem sh_ap {N t g d : ℤ} (L : ℕ) :
    sh N t ((range L).image (fun i : ℕ => (g + i * d) % N)) =
      (range L).image (fun i : ℕ => ((g - t) + i * d) % N) := by
  ext r
  simp only [sh, mem_image, mem_range]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, by rw [Int.emod_sub_emod]; ring_nf⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, ⟨i, hi, rfl⟩, by rw [Int.emod_sub_emod]; ring_nf⟩

/-! ### The alignment lemma -/

theorem nuS_eq {N x0 y0 : ℤ} {X Y : Finset ℤ} (hN : 0 < N) (hX : ∀ x ∈ X, 0 ≤ x ∧ x < N)
    (hx0 : x0 ∈ X) (hy0 : y0 ∈ Y) (huq : UniqRep N X Y x0 y0) :
    nuS N X Y ((x0 + y0) % N) = {y0} := by
  ext y
  simp only [nuS, mem_filter, mem_singleton]
  constructor
  · rintro ⟨hy, hxy⟩
    refine (huq _ hxy y hy ?_).2
    rw [Int.emod_add_emod, sub_add_cancel, Int.emod_emod_of_dvd _ (dvd_refl N)]
  · rintro rfl
    refine ⟨hy0, ?_⟩
    rw [Int.emod_sub_emod, add_sub_cancel_right, Int.emod_eq_of_lt (hX x0 hx0).1 (hX x0 hx0).2]
    exact hx0

theorem uniq_comm {N x0 y0 : ℤ} {X Y : Finset ℤ} (huq : UniqRep N X Y x0 y0) :
    UniqRep N Y X y0 x0 := fun y hy x hx e => by
  rw [add_comm y, add_comm y0] at e
  exact (huq x hx y hy e).symm

/-- **Lemma `w4c:align`** (residue form): the statement used by `w4cConf_proof`. -/
def AlignHyp : Prop :=
  ∀ (N κU κV : ℤ) (U V : Finset ℤ), 0 < N →
    (∀ x ∈ U, 0 ≤ x ∧ x < N) → (∀ y ∈ V, 0 ≤ y ∧ y < N) → 2 ≤ U.card → 2 ≤ V.card →
    ((resid (U + V) N).card : ℤ) + 1 = U.card + V.card →
    κU ∈ U → κV ∈ V → UniqRep N U V κU κV →
    ∃ g, 1 ≤ g ∧ g < N ∧ g ∣ N ∧
      (∀ x ∈ U, x % g ≠ κU % g → ∀ x', 0 ≤ x' → x' < N → x' % g = x % g → x' ∈ U) ∧
      (∀ y ∈ V, y % g ≠ κV % g → ∀ y', 0 ≤ y' → y' < N → y' % g = y % g → y' ∈ V) ∧
      ((resid (resid U g + resid V g) g).card : ℤ) + 1 = (resid U g).card + (resid V g).card ∧
      UniqRep g (resid U g) (resid V g) (κU % g) (κV % g) ∧
      (g = 1 → ElemPair N U V)

/-- **Lemma `w4c:align`** (residue form), from `GryKSTHyp` (the paper's derivation). -/
theorem align (hG : GryKSTHyp) {N κU κV : ℤ} {U V : Finset ℤ} (hN : 0 < N)
    (hUb : ∀ x ∈ U, 0 ≤ x ∧ x < N) (hVb : ∀ y ∈ V, 0 ≤ y ∧ y < N) (hU2 : 2 ≤ U.card)
    (hV2 : 2 ≤ V.card) (hcr : ((resid (U + V) N).card : ℤ) + 1 = U.card + V.card)
    (hκU : κU ∈ U) (hκV : κV ∈ V) (huq : UniqRep N U V κU κV) :
    ∃ g, 1 ≤ g ∧ g < N ∧ g ∣ N ∧
      (∀ x ∈ U, x % g ≠ κU % g → ∀ x', 0 ≤ x' → x' < N → x' % g = x % g → x' ∈ U) ∧
      (∀ y ∈ V, y % g ≠ κV % g → ∀ y', 0 ≤ y' → y' < N → y' % g = y % g → y' ∈ V) ∧
      ((resid (resid U g + resid V g) g).card : ℤ) + 1 = (resid U g).card + (resid V g).card ∧
      UniqRep g (resid U g) (resid V g) (κU % g) (κV % g) ∧
      (g = 1 → ElemPair N U V) := by
  classical
  obtain ⟨u0, hu0, hu0κ⟩ := exists_mem_ne (show 1 < U.card by omega) κU
  obtain ⟨v0, hv0, hv0κ⟩ := exists_mem_ne (show 1 < V.card by omega) κV
  obtain ⟨A, hA⟩ : ∃ A, A = sh N u0 U := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = sh N v0 V := ⟨_, rfl⟩
  have hAb : ∀ x ∈ A, 0 ≤ x ∧ x < N := by rw [hA]; exact sh_bd hN
  have hBb : ∀ x ∈ B, 0 ≤ x ∧ x < N := by rw [hB]; exact sh_bd hN
  have hcA : A.card = U.card := by rw [hA]; exact card_sh hUb
  have hcB : B.card = V.card := by rw [hB]; exact card_sh hVb
  have h0A : (0 : ℤ) ∈ A := by rw [hA]; exact mem_image.2 ⟨u0, hu0, by simp⟩
  have h0B : (0 : ℤ) ∈ B := by rw [hB]; exact mem_image.2 ⟨v0, hv0, by simp⟩
  obtain ⟨as, has⟩ : ∃ s, s = (κU - u0) % N := ⟨_, rfl⟩
  obtain ⟨bs, hbs⟩ : ∃ s, s = (κV - v0) % N := ⟨_, rfl⟩
  have has0 : as ≠ 0 := by
    intro e
    rw [has] at e
    have hd : N ∣ κU - u0 := Int.dvd_of_emod_eq_zero e
    exact hu0κ (eq_of_dvd_of_bounds (hUb u0 hu0).1 (hUb u0 hu0).2 (hUb κU hκU).1 (hUb κU hκU).2
      (by rw [show u0 - κU = -(κU - u0) by ring]; exact (dvd_neg).2 hd))
  have hbs0 : bs ≠ 0 := by
    intro e
    rw [hbs] at e
    have hd : N ∣ κV - v0 := Int.dvd_of_emod_eq_zero e
    exact hv0κ (eq_of_dvd_of_bounds (hVb v0 hv0).1 (hVb v0 hv0).2 (hVb κV hκV).1 (hVb κV hκV).2
      (by rw [show v0 - κV = -(κV - v0) by ring]; exact (dvd_neg).2 hd))
  have hasA : as ∈ A := by rw [hA, has]; exact mem_image.2 ⟨κU, hκU, rfl⟩
  have hbsB : bs ∈ B := by rw [hB, hbs]; exact mem_image.2 ⟨κV, hκV, rfl⟩
  have huqAB : UniqRep N A B as bs := by
    rw [hA, hB, has, hbs]; exact uniq_sh hN hUb hVb hκU hκV huq
  have hcrAB : ((resid (A + B) N).card : ℤ) + 1 = A.card + B.card := by
    rw [hcA, hcB, hA, hB, resid_sh_add, card_sh (fun z hz => resid_bd hN hz)]; exact hcr
  obtain ⟨x, hx⟩ : ∃ x, x = (as + bs) % N := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact Int.emod_nonneg _ hN.ne'
  have hx1 : x < N := by rw [hx]; exact Int.emod_lt_of_pos _ hN
  have hnu : nuS N A B x = {bs} := by rw [hx]; exact nuS_eq hN hAb hasA hbsB huqAB
  have hnu' : nuS N B A x = {as} := by
    rw [hx, add_comm]; exact nuS_eq hN hBb hbsB hasA (uniq_comm huqAB)
  have hxS : x ∈ resid (A + B) N := by rw [hx]; exact mem_resid.2 ⟨as + bs, add_mem_add hasA hbsB, rfl⟩
  have hxS' : x ∈ resid (B + A) N := by rw [add_comm]; exact hxS
  have hxA : x ∉ A := by
    intro hxA
    have : (0 : ℤ) ∈ nuS N A B x :=
      mem_filter.2 ⟨h0B, by rw [sub_zero, Int.emod_eq_of_lt hx0 hx1]; exact hxA⟩
    rw [hnu, mem_singleton] at this; exact hbs0 this.symm
  have hxB : x ∉ B := by
    intro hxB
    have : (0 : ℤ) ∈ nuS N B A x :=
      mem_filter.2 ⟨h0A, by rw [sub_zero, Int.emod_eq_of_lt hx0 hx1]; exact hxB⟩
    rw [hnu', mem_singleton] at this; exact has0 this.symm
  obtain ⟨g, A1, A0, B1, B0, hg1, hgN, hgd, hAu, hAd, hBu, hBd, hA0n, hB0n, pA1, pB1, cA0, cB0,
    hi, hii, hiii, hiii', hiv⟩ :=
    hG N A B hN hAb hBb h0A h0B hcrAB (fun _ => ⟨x, hx0, hx1, by rw [hnu, card_singleton]⟩)
  have hg0 : 0 < g := by omega
  -- the special elements lie in the aperiodic parts
  have hbs0' : bs ∈ B0 := by
    have : bs ∈ B1 ∪ B0 := by rw [hBu]; exact hbsB
    rcases mem_union.1 this with h | h
    · exact absurd hnu (hiii bs h x hxS hxA)
    · exact h
  have has0' : as ∈ A0 := by
    have : as ∈ A1 ∪ A0 := by rw [hAu]; exact hasA
    rcases mem_union.1 this with h | h
    · exact absurd hnu' (hiii' as h x hxS' hxB)
    · exact h
  refine ⟨g, hg1, hgN, hgd, ?_, ?_, ?_, ?_, ?_⟩
  · -- `U` outside the class of `κ_U` is full
    intro y hy hyc y' hy'0 hy'1 hy'e
    have hyA : (y - u0) % N ∈ A := by rw [hA]; exact mem_image.2 ⟨y, hy, rfl⟩
    have hyA1 : (y - u0) % N ∈ A1 := by
      have : (y - u0) % N ∈ A1 ∪ A0 := by rw [hAu]; exact hyA
      rcases mem_union.1 this with h | h
      · exact h
      · exfalso; apply hyc
        have := cA0 _ h _ has0'
        rw [has, Int.emod_emod_of_dvd _ hgd, Int.emod_emod_of_dvd _ hgd] at this
        have e2 := Int.ModEq.add_right u0 this
        simpa [Int.ModEq] using e2
    have := pA1 _ hyA1 ((y' - u0) % N) (Int.emod_nonneg _ hN.ne') (Int.emod_lt_of_pos _ hN) (by
      rw [Int.emod_emod_of_dvd _ hgd, Int.emod_emod_of_dvd _ hgd]
      exact Int.ModEq.sub_right u0 hy'e)
    have hin : (y' - u0) % N ∈ A := by rw [← hAu]; exact mem_union_left _ this
    rw [hA, mem_sh hN hUb (Int.emod_nonneg _ hN.ne') (Int.emod_lt_of_pos _ hN), Int.emod_add_emod,
      sub_add_cancel, Int.emod_eq_of_lt hy'0 hy'1] at hin
    exact hin
  · intro y hy hyc y' hy'0 hy'1 hy'e
    have hyB : (y - v0) % N ∈ B := by rw [hB]; exact mem_image.2 ⟨y, hy, rfl⟩
    have hyB1 : (y - v0) % N ∈ B1 := by
      have : (y - v0) % N ∈ B1 ∪ B0 := by rw [hBu]; exact hyB
      rcases mem_union.1 this with h | h
      · exact h
      · exfalso; apply hyc
        have := cB0 _ h _ hbs0'
        rw [hbs, Int.emod_emod_of_dvd _ hgd, Int.emod_emod_of_dvd _ hgd] at this
        have e2 := Int.ModEq.add_right v0 this
        simpa [Int.ModEq] using e2
    have := pB1 _ hyB1 ((y' - v0) % N) (Int.emod_nonneg _ hN.ne') (Int.emod_lt_of_pos _ hN) (by
      rw [Int.emod_emod_of_dvd _ hgd, Int.emod_emod_of_dvd _ hgd]
      exact Int.ModEq.sub_right v0 hy'e)
    have hin : (y' - v0) % N ∈ B := by rw [← hBu]; exact mem_union_left _ this
    rw [hB, mem_sh hN hVb (Int.emod_nonneg _ hN.ne') (Int.emod_lt_of_pos _ hN), Int.emod_add_emod,
      sub_add_cancel, Int.emod_eq_of_lt hy'0 hy'1] at hin
    exact hin
  · -- (ii) transported
    have hRU : ∀ z ∈ resid U g, 0 ≤ z ∧ z < g := fun z hz => resid_bd hg0 hz
    have hRV : ∀ z ∈ resid V g, 0 ≤ z ∧ z < g := fun z hz => resid_bd hg0 hz
    rw [hA, hB, resid_sh hgd, resid_sh hgd, resid_sh_add,
      card_sh (N := g) (t := u0 + v0) (fun z hz => resid_bd hg0 hz),
      card_sh (N := g) (t := u0) hRU, card_sh (N := g) (t := v0) hRV] at hii
    exact hii
  · -- (i) transported back
    have h1 := hi as has0' bs hbs0'
    have hRU : ∀ z ∈ sh g u0 (resid U g), 0 ≤ z ∧ z < g := sh_bd hg0
    have hRV : ∀ z ∈ sh g v0 (resid V g), 0 ≤ z ∧ z < g := sh_bd hg0
    rw [hA, hB, resid_sh hgd, resid_sh hgd] at h1
    have hmU : as % g ∈ sh g u0 (resid U g) := by
      rw [← resid_sh hgd, ← hA]; exact mem_resid.2 ⟨as, hasA, rfl⟩
    have hmV : bs % g ∈ sh g v0 (resid V g) := by
      rw [← resid_sh hgd, ← hB]; exact mem_resid.2 ⟨bs, hbsB, rfl⟩
    have h2 := uniq_sh (s := -u0) (t := -v0) hg0 hRU hRV hmU hmV h1
    rw [sh_sh hg0 (fun z hz => resid_bd hg0 hz), sh_sh hg0 (fun z hz => resid_bd hg0 hz)] at h2
    have e1 : (as % g - -u0) % g = κU % g := by
      rw [has, Int.emod_emod_of_dvd _ hgd, Int.emod_sub_emod]; ring_nf
    have e2 : (bs % g - -v0) % g = κV % g := by
      rw [hbs, Int.emod_emod_of_dvd _ hgd, Int.emod_sub_emod]; ring_nf
    rwa [e1, e2] at h2
  · -- the case `H_a = G`
    intro hg1'
    subst hg1'
    have hA1e : A1 = ∅ := by
      by_contra hne
      obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.2 hne
      obtain ⟨w, hw⟩ := hA0n
      have hwA : w ∈ A := by rw [← hAu]; exact mem_union_right _ hw
      have hwA1 := pA1 z hz w (hAb w hwA).1 (hAb w hwA).2 (by simp)
      exact disjoint_left.1 hAd hwA1 hw
    have hB1e : B1 = ∅ := by
      by_contra hne
      obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.2 hne
      obtain ⟨w, hw⟩ := hB0n
      have hwB : w ∈ B := by rw [← hBu]; exact mem_union_right _ hw
      have hwB1 := pB1 z hz w (hBb w hwB).1 (hBb w hwB).2 (by simp)
      exact disjoint_left.1 hBd hwB1 hw
    have hA0A : A0 = A := by rw [← hAu, hA1e, empty_union]
    have hB0B : B0 = B := by rw [← hBu, hB1e, empty_union]
    rw [hA0A, hB0B] at hiv
    rcases hiv with h | h | ⟨d, g1, g2, -, hP1, hP2, hord, -, -⟩ | ⟨hsz, -⟩ | ⟨-, -, -, -, -, hIV⟩
    · omega
    · omega
    · right; right; left
      refine ⟨g1 + u0, g2 + v0, d, ?_, ?_, ?_⟩
      · have := congrArg (sh N (-u0)) hP1
        rw [hA, sh_sh hN hUb, sh_ap, card_sh hUb, show g1 - -u0 = g1 + u0 by ring] at this
        exact this
      · have := congrArg (sh N (-v0)) hP2
        rw [hB, sh_sh hN hVb, sh_ap, card_sh hVb, show g2 - -v0 = g2 + v0 by ring] at this
        exact this
      · rw [← hcA, ← hcB]; exact hord
    · right; right; right; left
      rw [Int.ediv_one] at hsz
      push_cast at hsz
      omega
    · exact absurd (by rw [hnu, card_singleton]) (hIV x hx0 hx1)

/-- `AlignHyp` from `GryKSTHyp`. -/
theorem alignHyp_of_gkst (hG : GryKSTHyp) : AlignHyp :=
  fun _ _ _ _ _ hN hUb hVb hU2 hV2 hcr hκU hκV huq => align hG hN hUb hVb hU2 hV2 hcr hκU hκV huq

end Uq

end BridgePlan.Finite
