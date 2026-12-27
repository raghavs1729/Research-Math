import P.Circle.Line
import P.Circle.OverlapStatements
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Circle/LineStatements — B2.10 (restated with `SeparatedResponse`), B2.11, B2.17, and the U11/U12 chain
of B2.18


* `lineStructure_resp` is `lineStructure` (OverlapStatements) phrased with `SeparatedResponse`.
* `overlapIdentity` is (6) of gradientoverlap.md l.186–229, for **every** separated response with the
  line property and **every** normalization `u_s` of the evaluations (quadraticsection.md l.19–25 with
  gradientoverlap.md l.175–177). (7) is its immediate consequence (differences of rows) and is not
  stated separately.
* `pfaffianSquareFactor` is commuting.md (1) l.67–75 in squared form (`det = Pf²`); the Pfaffian form
  needs `Matrix.pf` (`lean/P/Pfaffian/Basic.lean`).
* **U11/U12** (secondsections.md l.27–69, 169–173, 226–241): the simultaneous-zero test `M₀`, its
  kernel `H'`, the forms `B'` and their rank `g`, and the four relations `b_E ≤ g`, `g ≤ b_D`,
  `b_D = g` (uses claim (3)) and `g = b_E` (U12: uses `b_D = g`, R1's weakest step). Together they
  give `claim4`.
-/

open Matrix Module Classical

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- **B2.9–B2.10**, with the response as a structure. -/
abbrev lineStructure_respStatement : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (hU : UnitaryRankBound) (MM : MatchedMinimum m₁ m₂ m₃),
    ∃ Rsp : SeparatedResponse m₁ m₂ m₃, IsLineResponse MM.T Rsp

/-- grid data `v(s)` of all three lists (with phases), from digit coefficients `a` -/
def gridV (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (a : Fin 3 → ZMod Q → ℂ)
    (s : ZMod Q) : Idx m₁ m₂ m₃ → ℂ :=
  assemble (vData Q (arcReps Q MM.T.A true) (a 0) s) (vData Q (arcReps Q MM.T.B true) (a 1) s)
    (vData Q (arcReps Q MM.T.C false) (a 2) s)

/-- per-arc derivative data `p(s)` (gradientoverlap.md l.73) -/
def gridP (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (a : Fin 3 → ZMod Q → ℂ)
    (s : ZMod Q) : Idx m₁ m₂ m₃ → ℂ :=
  let pv := fun {m : ℕ} (X : ArcList m) (I : Fin m → Finset ℤ) (al : ZMod Q → ℂ) =>
    fun i => ∑ u ∈ I i, ((u : ℂ) / Q - X.b i) * al u * zeta Q ^ (s.val * (u : ZMod Q).val)
  assemble (pv MM.T.A (arcReps Q MM.T.A true) (a 0)) (pv MM.T.B (arcReps Q MM.T.B true) (a 1))
    (pv MM.T.C (arcReps Q MM.T.C false) (a 2))

/-- line coordinates `r_l(s) = u_l(p(s)) + F_l(v(s))` -/
def lineCoord (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (Q : ℕ) [NeZero Q]
    (a : Fin 3 → ZMod Q → ℂ) (l : Fin 3) (s : ZMod Q) : ℂ :=
  listSum l (gridP MM Q a s) + Rsp.F l (gridV MM Q a s)

/-- **B2.11** overlap identity (6) (gradientoverlap.md l.186–229). -/
abbrev overlapIdentityStatement : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃)
    (hR : IsLineResponse MM.T Rsp),
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q →
      let R := ⌊MM.T.A.mass * Q⌋₊ - L
      let X0 := digits MM Q
      Generically (fun c =>
        let x := inputsOf Q R X0 c
        let a := fun l => digitsOf Q (x l)
        let run := Finset.univ.filter (fun s : ZMod Q => s ∈ Srun Q R)
        let om := Finset.univ.filter (fun t : ZMod Q => t ∈ Omega Q R)
        ∀ u : ZMod Q → (ZMod Q → ℂ) →ₗ[ℂ] ℂ,
          (∀ s ∈ Srun Q R, ∀ f ∈ multipliers Q R X0 x, ∀ l Y, IsExt Q R X0 x l f Y →
            Y s = lineCoord MM Rsp Q a l s * u s f) →
          ∀ (nb : ℕ) (fb gb : Fin nb → ZMod Q → ℂ),
            (∀ b, fb b ∈ multipliers Q R X0 x) → (∀ b, gb b ∈ multipliers Q R X0 x) →
            let H := fun t => ∑ b, fb b t * gb b t
            let h := fun s => ∑ b, u s (fb b) * u s (gb b)
            let φ := fun w : ℤ => -∑ t ∈ om, x 2 t * H t * zeta Q ^ (t.val * (w : ZMod Q).val)
            ∃ d : ZMod Q → ℂ, ∀ (i : Fin m₁) (j : Fin m₂),
              ∀ uu ∈ arcReps Q MM.T.A true i, ∀ vv ∈ arcReps Q MM.T.B true j,
                φ (uu + vv) = ∑ s ∈ run,
                  (h s * lineCoord MM Rsp Q a 2 s *
                      (alpha MM.T Rsp 1 0 (gridV MM Q a s) (Sum.inl i) +
                        alpha MM.T Rsp 1 1 (gridV MM Q a s) (Sum.inr (Sum.inl j)) +
                        ((uu + vv : ℤ) : ℂ) / Q) + d s) *
                    zeta Q ^ (s.val * (((uu + vv : ℤ)) : ZMod Q).val))

/-! ### U11 / U12: the simultaneous-zero test -/

/-- the field `ℂ(x, p)` -/
abbrev Kxp (m₁ m₂ m₃ : ℕ) := GenField (Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃) ℂ

/-- generic `x ∈ E` and generic `p` -/
def genX : Idx m₁ m₂ m₃ → Kxp m₁ m₂ m₃ := fun v =>
  genPt (Sum.inl v) - (∑ w ∈ Finset.univ.filter (fun w => listOf w = listOf v), genPt (Sum.inl w)) /
    ((Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = listOf v)).card : Kxp m₁ m₂ m₃)
def genP : Idx m₁ m₂ m₃ → Kxp m₁ m₂ m₃ := fun v => genPt (Sum.inr v)

/-- `M₀ = ι_x S + ι_p J` (secondsections.md l.29–32) -/
def M0 (T : Trio m₁ m₂ m₃) : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Kxp m₁ m₂ m₃) :=
  contract T.Sexp genX + contract Jform genP

/-- directions `M₁(v,w) = ι_v S + ι_w J`, `v ∈ E_i`, `w ∈ D_i` (l.36–39) -/
def dirMat (T : Trio m₁ m₂ m₃) (v w : Idx m₁ m₂ m₃ → Kxp m₁ m₂ m₃) :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Kxp m₁ m₂ m₃) :=
  contract T.Sexp v + contract Jform w

/-- `B'(h,l) = M₀(C₁h, C₂l)` computed on a coordinate set `J` with `M₀_JJ` invertible (U11 shape) -/
def formB' (T : Trio m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃))
    (d1 d2 : (Idx m₁ m₂ m₃ → Kxp m₁ m₂ m₃) × (Idx m₁ m₂ m₃ → Kxp m₁ m₂ m₃))
    (h l : Idx m₁ m₂ m₃ → Kxp m₁ m₂ m₃) : Kxp m₁ m₂ m₃ :=
  let MJ : Matrix J J (Kxp m₁ m₂ m₃) := fun a b => M0 T a.1 b.1
  let t := fun (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Kxp m₁ m₂ m₃)) (y : Idx m₁ m₂ m₃ → _) =>
    fun j : J => (Mᵀ *ᵥ y) j.1
  t (dirMat T d1.1 d1.2) h ⬝ᵥ (MJ⁻¹ *ᵥ t (dirMat T d2.1 d2.2) l)

/-- admissible direction pairs: `(v,w)` with `v ∈ E ∩ D_i`, `w ∈ D_i`, both pairs on one list `i` -/
def dirPairs : Set (((Idx m₁ m₂ m₃ → Kxp m₁ m₂ m₃) × (Idx m₁ m₂ m₃ → Kxp m₁ m₂ m₃)) ×
    ((Idx m₁ m₂ m₃ → Kxp m₁ m₂ m₃) × (Idx m₁ m₂ m₃ → Kxp m₁ m₂ m₃))) :=
  {dd | ∃ i : Fin 3, dd.1.1 ∈ zeroSum ⊓ onList i ∧ dd.1.2 ∈ onList i ∧
    dd.2.1 ∈ zeroSum ⊓ onList i ∧ dd.2.2 ∈ onList i}

/-- `g`: the largest rank on `H'` (spanned by `hs`) of a combination of forms `B'` (l.55) -/
def gOf (T : Trio m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) {r : ℕ}
    (hs : Fin r → Idx m₁ m₂ m₃ → Kxp m₁ m₂ m₃) : ℕ :=
  sSup {n | ∃ (k : ℕ) (dd : Fin k → _) (c : Fin k → Kxp m₁ m₂ m₃), (∀ t, dd t ∈ dirPairs) ∧
    n = (Matrix.of fun a b : Fin r =>
      ∑ t, c t * formB' T J (dd t).1 (dd t).2 (hs a) (hs b)).rank}

/-- hypotheses fixing the spanning family of `H' = ker M₀` and a coordinate set for `M₀` -/
def GData (T : Trio m₁ m₂ m₃) (J : Finset (Idx m₁ m₂ m₃)) {r : ℕ}
    (hs : Fin r → Idx m₁ m₂ m₃ → Kxp m₁ m₂ m₃) : Prop :=
  Submodule.span _ (Set.range hs) = LinearMap.ker (M0 T).mulVecLin ∧
    J.card = (M0 T).rank ∧ (Matrix.of fun a b : J => M0 T a.1 b.1).det ≠ 0

end Circle
