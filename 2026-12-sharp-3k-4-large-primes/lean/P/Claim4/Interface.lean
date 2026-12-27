import P.Claim4.GLeBProof
import P.Claim4.Final

/-!
# Claim (4) from inputs in the source's form (generic grid inputs, uniform constants)

`Claim4Data` (Refined.lean) has `g_le_b` as a field and treats the section dimension `n Q` as one number per grid
order. The source states the three grid inequalities for **generic inputs** at each admissible order, with constants
chosen before `Q` (UNCLEAR U9; the grid block states `Claim3Large` and `upper_of_separation` this way). This file
* replaces `g_le_b` by the scalar test (`Trio.gGen_le_bGen`, GLeBProof.lean);
* takes `six`, `upper`, `count` in the generic form: the section dimension `sec Q c` depends on the grid order `Q`
  and the input `c` (coefficients of the inputs, a point of `ℂ^ι`), and each inequality holds `Generically` in `c`
  for every admissible `Q`, with one constant;
* proves claim (4) from them (`claim4_of_grid`), choosing for each `Q` one input that is generic for all three
  (`Generically.exists`);
* gives the adapter from the grid block's form of claim (3) to `upper` (`upper_of_multipliers`): if the sections
  inject into `P^{2N}` up to a bounded open-list cost (`sec ≤ 2N dim P + D`, secondsections.md l.214–228, paper
  Prop. bg "Upper bound"), the grid's statement `∀ n D, n ≤ 2N dim P + D → n ≤ N Q a + (N C + D)` (as proved by
  `Circle.Grid.upper_of_separation`) gives `upper`.
-/

noncomputable section

namespace Circle

open MvPolynomial

/-- a generic property over `ℂ` has a witness -/
theorem Generically.exists {σ : Type*} {P : (σ → ℂ) → Prop} (h : Generically P) : ∃ x, P x := by
  obtain ⟨p, hp, hP⟩ := h
  obtain ⟨x, hx⟩ := MvPolynomial.exists_eval_ne_zero' hp
  exact ⟨x, hP x hx⟩

theorem generically_true {σ : Type*} : Generically (fun _ : σ → ℂ => True) :=
  ⟨1, one_ne_zero, fun _ _ => trivial⟩

variable {m₁ m₂ m₃ : ℕ}

/-- **the inputs of claim (4) in the source's form** -/
structure Claim4Grid (T : Trio m₁ m₂ m₃) where
  /-- the response-leaf facts (responseleaves.md) -/
  leaf : T.LeafFacts
  /-- the scalar test (secondsections.md l.33; gives `g ≤ b`) -/
  scalar : T.ScalarTest
  /-- the auxiliary dimension `ν` -/
  N : ℕ
  N_pos : 0 < N
  /-- admissible grid orders -/
  Adm : ℕ → Prop
  Adm_unbounded : ∀ M : ℕ, ∃ Q, Adm Q ∧ M ≤ Q
  /-- the index set of the input coefficients at order `Q` (e.g. bases of the `W_l`, whose dimensions depend on
  `Q`) -/
  ι : ℕ → Type
  /-- `n_L + n_R` at order `Q` for the inputs with coefficients `c` -/
  sec : (Q : ℕ) → (ι Q → ℂ) → ℕ
  /-- inequality (6), l.199–212 (paper Prop. bg, lower bound, doubled) -/
  six : ∃ C : ℝ, ∀ Q, Adm Q → Generically fun c =>
    (N : ℝ) * Q * (2 * (4 * T.A.mass - 1) + ((T.bGen : ℝ) - T.gGen) * T.A.mass) - C ≤ sec Q c
  /-- l.214–228 (paper Prop. bg, upper bound) -/
  upper : ∃ C : ℝ, ∀ Q, Adm Q → Generically fun c => (sec Q c : ℝ) ≤ N * Q * T.A.mass + C
  /-- l.230–241 with quarter/rankcheck.md (paper Prop. gbE) -/
  count : T.gGen = T.bGen → T.bEGen < T.gGen → ∃ C : ℝ, ∀ Q, Adm Q → Generically fun c => (sec Q c : ℝ) ≤ C

namespace Claim4Grid

variable {T : Trio m₁ m₂ m₃} (I : Claim4Grid T)

/-- the three constants -/
def C6 : ℝ := I.six.choose
def CU : ℝ := I.upper.choose
def CC : ℝ := if h : T.gGen = T.bGen ∧ T.bEGen < T.gGen then (I.count h.1 h.2).choose else 0

/-- what the chosen input at order `Q` must satisfy -/
def Good (Q : ℕ) (c : I.ι Q → ℂ) : Prop :=
  ((I.N : ℝ) * Q * (2 * (4 * T.A.mass - 1) + ((T.bGen : ℝ) - T.gGen) * T.A.mass) - I.C6 ≤ I.sec Q c) ∧
  ((I.sec Q c : ℝ) ≤ I.N * Q * T.A.mass + I.CU) ∧
  (T.gGen = T.bGen ∧ T.bEGen < T.gGen → (I.sec Q c : ℝ) ≤ I.CC)

theorem good_generically {Q : ℕ} (hQ : I.Adm Q) : Generically (I.Good Q) := by
  have h6 := I.six.choose_spec Q hQ
  have hU := I.upper.choose_spec Q hQ
  have hC : Generically fun c => T.gGen = T.bGen ∧ T.bEGen < T.gGen → (I.sec Q c : ℝ) ≤ I.CC := by
    by_cases h : T.gGen = T.bGen ∧ T.bEGen < T.gGen
    · have := (I.count h.1 h.2).choose_spec Q hQ
      refine this.mono fun c hc _ => ?_
      rw [CC, dif_pos h]; exact hc
    · exact generically_true.mono fun c _ hh => absurd hh h
  exact (h6.and (hU.and hC)).mono fun c hc => hc

open Classical in
/-- one input per admissible order, generic for all three inequalities -/
def input (Q : ℕ) : I.ι Q → ℂ := if hQ : I.Adm Q then (I.good_generically hQ).exists.choose else 0

theorem input_good {Q : ℕ} (hQ : I.Adm Q) : I.Good Q (I.input Q) := by
  classical
  unfold input
  rw [dif_pos hQ]; exact (I.good_generically hQ).exists.choose_spec

/-- the refined data of `Claim4Data` -/
def toData : Claim4Data T where
  leaf := I.leaf
  g_le_b := T.gGen_le_bGen I.scalar
  N := I.N
  N_pos := I.N_pos
  S := {Q | I.Adm Q}
  S_unbounded := fun M => by obtain ⟨Q, hQ, hMQ⟩ := I.Adm_unbounded M; exact ⟨Q, hQ, hMQ⟩
  n := fun Q => I.sec Q (I.input Q)
  six := ⟨I.C6, fun Q hQ => (I.input_good hQ).1⟩
  upper := ⟨I.CU, fun Q hQ => (I.input_good hQ).2.1⟩
  count := fun h1 h2 => ⟨I.CC, fun Q hQ => (I.input_good hQ).2.2 ⟨h1, h2⟩⟩

end Claim4Grid

/-- **claim (4)** from the inputs in the source's form -/
theorem claim4_of_grid (T : Trio m₁ m₂ m₃) (ha : 1 / 4 < T.A.mass) (I : Claim4Grid T) : Claim4Stmt T :=
  claim4_of_data T ha I.toData

/-- **adapter for `upper`**: the grid block's form of claim (3) (`Circle.Grid.upper_of_separation`, for one band
`L`: constants `q₀, C` and, for admissible `Q` and generic inputs, `n ≤ 2N dim P + D → n ≤ N Q a + (N C + D)`)
plus the injection of sections into `P^{2N}` with open-list cost `D` gives `upper` in the form of `Claim4Grid`. -/
theorem upper_of_multipliers {ι : ℕ → Type*} (a : ℝ) (N : ℕ) (C D : ℝ) (Adm : ℕ → Prop)
    (dimP sec : (Q : ℕ) → (ι Q → ℂ) → ℕ)
    (hgrid : ∀ Q, Adm Q → Generically fun c => ∀ (N : ℕ) (n D : ℝ),
      n ≤ 2 * N * (dimP Q c : ℝ) + D → n ≤ N * Q * a + (N * C + D))
    (hinj : ∀ Q, Adm Q → Generically fun c => (sec Q c : ℝ) ≤ 2 * N * (dimP Q c : ℝ) + D) :
    ∃ C' : ℝ, ∀ Q, Adm Q → Generically fun c => (sec Q c : ℝ) ≤ N * Q * a + C' :=
  ⟨N * C + D, fun Q hQ => ((hgrid Q hQ).and (hinj Q hQ)).mono fun c hc => hc.1 N _ D hc.2⟩

end Circle
