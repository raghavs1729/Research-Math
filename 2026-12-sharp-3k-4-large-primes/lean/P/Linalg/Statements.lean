import P.Circle.B2Statements

/-!
# Linalg/Statements — target statements of the linear-algebra block (W1)

Each statement is a `Prop`; the proofs live in the other files of
`P/Linalg/` (all imported by the root `P/Linalg.lean`):
`localTest_rank_proof`, `localTest_le_twoR_proof`, `localTest_le_twoR_gen_proof`, `claim1_proof`,
`commuting_kernel_proof`, `Comp.tensorSquare_rank_proof`, `Shift.shift_bound_proof`.

* `LocalTestRankStmt` — B2.1, `localTest_rank` **with the extra hypothesis that the three
  lists are nonempty**. the formulation without this hypothesis is false without it: for `m₃ = 0` all of `Sexp`,
  `Jform` vanish (every alternating extension needs an index of list `C`), so the left side is `0`
  while the right side is `0 + 0 + 2·⌊3/2⌋ = 2`.
* `LocalTestLeTwoRStmt` — B2.2 exactly as in `B2Statements.lean` (over `ℂ`);
  `LocalTestLeTwoRGenStmt` — the same over any field with `ℂ`- and `ℝ`-algebra structures (no
  compatibility needed), which is what B2.4 uses at the generic point.
* `Claim1Stmt` — B2.4 exactly as in `B2Statements.lean`.
* `CommutingKernelStmt` — B2.16 exactly as in `B2Statements.lean`.
* `TensorSquareRankStmt` — B2.13 exactly as in `B2Statements.lean`.
* `ShiftBoundStmt` — the linear-algebra content of B2.14 together with B2.13's direct-sum part
  (gradientoverlap.md l.292–323): for `U ⊆ F^S`, if `U²` contains no coordinate unit vector and `d` is
  an injective diagonal, then `2 dim U ≤ dim U² + (dim (U² + d·U²) − dim U²)`. The grid estimate
  `dim (U² + D₀U²) − dim U² ≤ (m+n+l)²` (digit shifting, l.278–290) is grid work, not stated here.
-/

open Matrix Module

noncomputable section

namespace Circle

/-- **B2.1** (corrected: nonempty lists) -/
def LocalTestRankStmt : Prop :=
  ∀ {F : Type} [Field F] [Algebra ℝ F] {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)
    (v : Idx m₁ m₂ m₃ → F), v ∈ zeroSum → 0 < m₁ → 0 < m₂ → 0 < m₃ →
    sSup {n | ∃ p, n = (contract T.Sexp v + contract Jform p).rank} =
      restrictRank (contract T.Sexp v) zeroSum + 2 * jOf T v + 2 * ((3 - jOf T v) / 2)

/-- **B2.2** as stated in `B2Statements.lean` -/
def LocalTestLeTwoRStmt : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (v p : Idx m₁ m₂ m₃ → ℂ), v ∈ zeroSum →
    (contract T.Sexp v + contract Jform p).rank ≤ twoR T

/-- **B2.2** over any field containing `ℂ` -/
def LocalTestLeTwoRGenStmt : Prop :=
  ∀ {L : Type} [Field L] [Algebra ℂ L] [Algebra ℝ L] {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)
    (v p : Idx m₁ m₂ m₃ → L), v ∈ zeroSum →
    (contract T.Sexp v + contract Jform p).rank ≤ twoR T

/-- **B2.4** as stated in `B2Statements.lean` -/
def Claim1Stmt : Prop :=
  UnitaryRankBound → ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃),
    twoR MM.T = twoK MM.T + 2 ∧ jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0

/-- **B2.16** as stated in `B2Statements.lean` -/
def CommutingKernelStmt : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {m₁ m₂ m₃ : ℕ}
    (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → F),
    ((∀ a b c, τ a b c = -τ b a c) ∧ (∀ a b c, τ a b c = -τ a c b) ∧ ∀ a c, τ a a c = 0) →
    ∀ (x : Idx m₁ m₂ m₃ → F), (∀ y, (contract τ y).rank ≤ (contract τ x).rank) →
    ∀ (h h' : Idx m₁ m₂ m₃ → F), contract τ x *ᵥ h = 0 → contract τ x *ᵥ h' = 0 →
    (∀ y, ∑ a, ∑ b, h a * h' b * τ a b y = 0) ∧
    ∀ (J : Finset (Idx m₁ m₂ m₃)), (Matrix.of fun a b : J => contract τ x a.1 b.1).det ≠ 0 →
      J.card = (contract τ x).rank →
      ∀ p q, secondForm τ x J p q h h' = secondForm τ x J p q h' h

/-- **B2.13** as stated in `B2Statements.lean` -/
def TensorSquareRankStmt : Prop :=
  ∀ {F : Type} [Field F] {S n : ℕ} (a : Fin S → Fin n → F), (∀ s, a s ≠ 0) →
    (∀ P : Finset (Fin S), P.Nonempty → P ≠ Finset.univ →
      Submodule.span F ((fun s => fun ij : Fin n × Fin n => a s ij.1 * a s ij.2) '' ↑P) ⊓
        Submodule.span F ((fun s => fun ij : Fin n × Fin n => a s ij.1 * a s ij.2) '' ↑Pᶜ) ≠ ⊥) →
    2 * finrank F (Submodule.span F (Set.range a)) ≤
      finrank F (Submodule.span F (Set.range fun s => fun ij : Fin n × Fin n =>
        a s ij.1 * a s ij.2)) + 1

/-- `U²`: the span of pointwise products -/
def sqSpan {F S : Type*} [Field F] (U : Submodule F (S → F)) : Submodule F (S → F) :=
  Submodule.span F {w | ∃ f ∈ U, ∃ g ∈ U, w = f * g}

/-- **B2.13 + B2.14** (linear algebra): the product-dimension estimate (8) of gradientoverlap.md -/
def ShiftBoundStmt : Prop :=
  ∀ {F : Type} [Field F] {S : Type} [Fintype S] [DecidableEq S] (U : Submodule F (S → F))
    (d : S → F), Function.Injective d → (∀ s, Pi.single s (1 : F) ∉ sqSpan U) →
    2 * finrank F U ≤ finrank F (sqSpan U) +
      (finrank F ↥(sqSpan U ⊔ (sqSpan U).map (LinearMap.pi fun s => d s • LinearMap.proj s)) -
        finrank F (sqSpan U))

end Circle
