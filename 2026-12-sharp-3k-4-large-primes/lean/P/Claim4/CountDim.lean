import P.Claim4.Claim4Ranks3
import P.Claim4.GridFacts
import P.Claim4.SecGrid

/-!
# `count`, the dimension step: from the vanishing of list sums at the run roots to a uniform bound

Paper Prop. gbE (w1-second.tex), last four sentences: if for every section `Y ∈ 𝒴₀` and every `e` the list sum
`y^{(1)}_e` vanishes at every run point `s ∈ S`, then `y^{(1)}_e ∈ W_1`, the map `Y ↦ (y^{(1)}_e)_e` is injective
(the injection of Prop. bg), and `dim 𝒴₀ ≤ ν dim W_1 = O(1)`.

* `Trio.finrank_secSpace0_le_of_vanish`: `dim 𝒴₀ ≤ ν dim W_1` under the vanishing (`RootVanishAt`);
* `finrank_Wspace_digits_le`: `dim W_1 ≤ m₁ + L + 1` uniformly in `Q` (`|𝔇_1| ≤ aQ + m₁`, `R = ⌊aQ⌋ − L`);
* `Trio.RootVanish`: the vanishing for both direction families (`y` and `y^swap`), generically;
* **`countHyp_of_rootVanish`**: `CountHyp MM lj` from `RootVanish` (for large `L`, admissible `Q`, when
  `g = b_D > b_E`).
-/

open Matrix Polynomial Module

set_option linter.unusedSectionVars false

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

namespace Trio

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

/-- all list-`0` sums of the sections in `𝒴₀` vanish on the run -/
def RootVanishAt (R : ℕ) (n₀ : ℕ) (lj : Fin n₀ → Fin 3) (x : Fin 3 → ZMod Q → ℂ)
    (y : Fin n₀ → Fin 2 → ZMod Q → ℂ) : Prop :=
  ∀ Y ∈ T.secSpace0 Q n₀ lj x y, ∀ e : Aux n₀, ∀ s ∈ Srun Q R, T.yl (Q := Q) Y e 0 s = 0

/-- `Y ↦ (y^{(0)}_e)_e` into `W_0^ν`, under the vanishing -/
def ylMap (R : ℕ) (n₀ : ℕ) (lj : Fin n₀ → Fin 3) (x : Fin 3 → ZMod Q → ℂ) (y : Fin n₀ → Fin 2 → ZMod Q → ℂ)
    (ok : T.GridOK Q) (hv : T.RootVanishAt Q R n₀ lj x y) :
    T.secSpace0 Q n₀ lj x y →ₗ[ℂ] (Aux n₀ → Wspace Q (T.resDigs Q 0) R) where
  toFun Y e := ⟨T.yl Y.1 e 0, T.yl_mem_Vspace Q ok Y.2 e 0, fun s hs => hv Y.1 Y.2 e s hs⟩
  map_add' Y Y' := by funext e; apply Subtype.ext; simp [yl_add]
  map_smul' c Y := by funext e; apply Subtype.ext; simp [yl_smul]

/-- **`dim 𝒴₀ ≤ ν dim W_0`** under the vanishing -/
theorem finrank_secSpace0_le_of_vanish (ok : T.GridOK Q) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (R : ℕ)
    (n₀ : ℕ) (lj : Fin n₀ → Fin 3) (x : Fin 3 → ZMod Q → ℂ) (hx : ∀ l, x l ∈ Vspace Q (T.resDigs Q l))
    (hx0 : ∀ s ∈ Omega Q R, x 0 s ≠ 0) (y : Fin n₀ → Fin 2 → ZMod Q → ℂ)
    (hVinj : ∀ l (g : ZMod Q → ℂ), g ∈ Vspace Q (T.resDigs Q l) → (∀ s ∈ Omega Q R, g s = 0) → g = 0)
    (hv : T.RootVanishAt Q R n₀ lj x y) :
    finrank ℂ (T.secSpace0 Q n₀ lj x y) ≤ 2 ^ n₀ * finrank ℂ (Wspace Q (T.resDigs Q 0) R) := by
  have hinj : Function.Injective (T.ylMap Q R n₀ lj x y ok hv) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Y hY
    have hm := T.secMult_injective Q ok h₁ h₂ h₃ R n₀ lj x hx hx0 y hVinj
    apply hm
    rw [map_zero]
    funext e
    apply Subtype.ext
    funext n
    have h0 : T.yl (Q := Q) Y.1 e 0 = 0 := congr_arg (fun F => ((F e : Wspace Q _ R) : ZMod Q → ℂ)) hY
    simp only [secMult, LinearMap.coe_mk, AddHom.coe_mk, fe, h0, Pi.zero_apply, zero_div, ite_self,
      Submodule.coe_zero]
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
  have hcard : Fintype.card (Aux n₀) = 2 ^ n₀ := by simp [Aux, Fintype.card_fun]
  rwa [hcard] at h1

end Trio

/-- **`dim W_0 ≤ m₁ + L + 1`**, uniformly in the admissible `Q` -/
theorem finrank_Wspace_digits_le (MM : MatchedMinimum m₁ m₂ m₃) (L : ℕ) (hL : 2 * (m₁ + m₂ + m₃) ≤ L)
    (Q : ℕ) [NeZero Q] (hadm : Admissible (12 * (m₁ + m₂ + m₃ + 1)) Q) :
    finrank ℂ (Wspace Q (digits MM Q 0) (⌊MM.T.A.mass * Q⌋₊ - L)) ≤ m₁ + L + 1 := by
  obtain ⟨hRQ, -, hDcard⟩ := digits_small MM L hL Q hadm
  set R := ⌊MM.T.A.mass * Q⌋₊ - L
  have hsub : Grid.runDigits Q MM.T.A true 1 ⊆ digits MM Q 0 := fun d hd =>
    (Grid.runDigits_mem Q MM.T.A true d hd).1
  have hR : R ≤ (digits MM Q 0).card := hDcard.trans (Finset.card_le_card hsub)
  have hW := Grid.finrank_Wspace_le Q R hRQ (digits MM Q 0) hR
  have hc := Grid.card_listDigits_le Q MM.T.A true
  have hc' : ((digits MM Q 0).card : ℝ) ≤ Q * MM.T.A.mass + m₁ := hc
  have haQ : 0 ≤ MM.T.A.mass * Q := by have := MM.quarter_lt; positivity
  have hfl : MM.T.A.mass * Q < ⌊MM.T.A.mass * Q⌋₊ + 1 := Nat.lt_floor_add_one _
  have hR' : (⌊MM.T.A.mass * Q⌋₊ : ℝ) ≤ R + L := by
    have : ⌊MM.T.A.mass * Q⌋₊ ≤ R + L := by omega
    exact_mod_cast this
  have : ((digits MM Q 0).card : ℝ) < R + (m₁ + L + 1) := by nlinarith
  have : (digits MM Q 0).card < R + (m₁ + L + 1) := by exact_mod_cast this
  omega

namespace Trio

variable (Q : ℕ) [NeZero Q]

/-- **the vanishing at the run roots** (paper Prop. gbE: `y^{(i)}(s) = 0`), for both direction families,
generically in the inputs -/
def RootVanish (MM : MatchedMinimum m₁ m₂ m₃) (L : ℕ) {n₀ : ℕ} (lj : Fin n₀ → Fin 3) : Prop :=
  Generically fun c : SecVar Q (⌊MM.T.A.mass * Q⌋₊ - L) (digits MM Q) n₀ → ℂ =>
    MM.T.RootVanishAt Q (⌊MM.T.A.mass * Q⌋₊ - L) n₀ lj (baseIn Q _ (digits MM Q) c) (dirIn Q _ (digits MM Q) lj c) ∧
    MM.T.RootVanishAt Q (⌊MM.T.A.mass * Q⌋₊ - L) n₀ lj (baseIn Q _ (digits MM Q) c)
      (swapDir Q (dirIn Q _ (digits MM Q) lj c))

end Trio

/-- **`count` from the vanishing at the run roots** -/
theorem countHyp_of_rootVanish (MM : MatchedMinimum m₁ m₂ m₃) {n₀ : ℕ} (lj : Fin n₀ → Fin 3)
    (h : ∃ L₁ q₁ : ℕ, 0 < q₁ ∧ ∀ L ≥ L₁, MM.T.gGen = MM.T.bGen → MM.T.bEGen < MM.T.gGen →
      ∀ Q, ∀ [NeZero Q], q₁ ∣ Q → MM.T.GridOK Q → Trio.RootVanish Q MM L lj) :
    CountHyp MM lj := by
  obtain ⟨L₁, q₁, hq₁, hv⟩ := h
  set M := m₁ + m₂ + m₃
  refine ⟨max L₁ (2 * M), q₁ * (12 * (M + 1)), by positivity, fun L hL hgb hbg => ?_⟩
  have hL1 : L₁ ≤ L := le_of_max_le_left hL
  have hL2 : 2 * M ≤ L := le_of_max_le_right hL
  have h₁ : 0 < m₁ := by have := MM.counts.1; omega
  have h₂ : 0 < m₂ := by have := MM.counts.2.1; omega
  have h₃ : 0 < m₃ := by have := MM.counts.2.2; omega
  refine ⟨2 * (2 ^ n₀ * (m₁ + L + 1) + m₃ * (2 ^ n₀ * 2)), fun Q _ hQ ok => ?_⟩
  have hQpos : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hadm : Admissible (12 * (M + 1)) Q := ⟨hQpos, dvd_trans (dvd_mul_left _ _) hQ⟩
  obtain ⟨-, hsmall, -⟩ := digits_small MM L hL2 Q hadm
  set R := ⌊MM.T.A.mass * Q⌋₊ - L
  have hd : MM.T.resDigs Q = digits MM Q := funext (resDigs_eq_digits MM Q)
  have hW := finrank_Wspace_digits_le MM L hL2 Q hadm
  refine ((hv L hL1 hgb hbg Q (dvd_trans (dvd_mul_right _ _) hQ) ok).and
    ((generic_hx0 MM L hL2 Q hadm).comp' Sum.inl Sum.inl_injective)).mono fun c ⟨⟨hv1, hv2⟩, hx0⟩ => ?_
  set x := Trio.baseIn Q R (digits MM Q) c
  have hx : ∀ l, x l ∈ Vspace Q (MM.T.resDigs Q l) := fun l => by
    rw [hd]; exact (Submodule.mem_inf.1 (Trio.baseIn_mem Q MM R c l)).1
  have hVinj : ∀ l (g : ZMod Q → ℂ), g ∈ Vspace Q (MM.T.resDigs Q l) → (∀ s ∈ Omega Q R, g s = 0) → g = 0 :=
    fun l g hg h0 => Grid.Vspace_inj_on_Omega Q R (digits MM Q l) (by have := hsmall l; omega) g
      (by rw [← hd]; exact hg) h0
  have hx0' : ∀ s ∈ Omega Q R, x 0 s ≠ 0 := hx0
  have bound : ∀ y, MM.T.RootVanishAt Q R n₀ lj x y →
      finrank ℂ (MM.T.secSpace Q n₀ lj x y) ≤ 2 ^ n₀ * (m₁ + L + 1) + m₃ * (2 ^ n₀ * 2) := by
    intro y hy
    have a1 := MM.T.finrank_secSpace_le Q n₀ lj x y
    have a2 := MM.T.finrank_secSpace0_le_of_vanish Q ok h₁ h₂ h₃ R n₀ lj x hx hx0' y hVinj hy
    rw [hd] at a2
    have a3 : 2 ^ n₀ * finrank ℂ (Wspace Q (digits MM Q 0) R) ≤ 2 ^ n₀ * (m₁ + L + 1) :=
      Nat.mul_le_mul_left _ hW
    omega
  have b1 := bound _ hv1
  have b2 := bound _ hv2
  have : MM.T.secSum Q R (digits MM Q) lj c ≤ 2 * (2 ^ n₀ * (m₁ + L + 1) + m₃ * (2 ^ n₀ * 2)) := by
    unfold Trio.secSum; exact (Nat.add_le_add b1 b2).trans (by omega)
  exact_mod_cast this

end Circle
