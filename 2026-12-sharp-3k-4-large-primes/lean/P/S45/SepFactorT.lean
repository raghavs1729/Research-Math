import P.S45.SepHFactor

/-!
# S45/SepFactorT — the factor definitions of `SepHFactor` over any trio (for the quarter port)

`SepHFactor` states `HvanAt`, `IsSepFactor`, `SepFactorExists`, `SepConjAt`, `sepF` with `S3 : S3Data MM.T`,
`ED : EigenData MM.T` for an implicit `MM : MatchedMinimum`; the definitions read nothing of `MM` but `MM.T`. Here the
same text over `{T : Trio m₁ m₂ m₃}` in the namespace `Circle.S45.Sep.TP` (names unchanged), and the bridge: at
`T = MM.T` each is the old one (`Iff.rfl`). Paper: w2-a7.tex l.756–758, l.767–769, l.783–786; at the quarter
`prop:w3-sep` (w3-norm.tex l.201–229: "the conclusions of Proposition w2-sep hold").
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

namespace TP

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {T : Trio m₁ m₂ m₃} {S3 : S3Data T} {ED : EigenData T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s₀ : Fin ED.n}

/-- `p(w,·)` vanishes on `L_i ∩ ker n_i` (w2-a7.tex l.767–769) -/
def HvanAt (AF : ActiveForm ED Δ Dx s₀) (w : 𝕂) (i : Fin 3) (p : Pwx m₁ m₂ m₃) : Prop :=
  ∀ y ∈ potKer AF i, ∑ a, AF.nv i a * y a = 0 → aeval (ptY w i y) p = 0

/-- an irreducible factor of `f_i(w^d, x)` vanishing on `L_i ∩ ker n_i` -/
def IsSepFactor (S3 : S3Data T) (AF : ActiveForm ED Δ Dx s₀) (w : 𝕂) (d : ℕ) (i : Fin 3)
    (p : Pwx m₁ m₂ m₃) : Prop :=
  Irreducible p ∧ p ∣ coverSubst d (S3.f i) ∧ HvanAt AF w i p

/-- on every list an irreducible factor of `f_i(w^{|Δ|}, x)` vanishing on `L_i ∩ ker n_i` -/
def SepFactorExists (S3 : S3Data T) (AF : ActiveForm ED Δ Dx s₀) (w : 𝕂) : Prop :=
  ∀ i : Fin 3, ∃ p, IsSepFactor S3 AF w Δ.card i p

/-- the rotations of every irreducible factor of `f_i(w^d,x)` are pairwise non-associate -/
def SepConjAt (S3 : S3Data T) (d : ℕ) : Prop :=
  ∀ i : Fin 3, ∀ p : Pwx m₁ m₂ m₃, Irreducible p → p ∣ coverSubst d (S3.f i) →
    ∀ j < d, ∀ k < d, j ≠ k → ¬ Associated (rot (zetaPow d j) p) (rot (zetaPow d k) p)

open Classical in
/-- the chosen `F_i` -/
def sepF (S3 : S3Data T) (AF : ActiveForm ED Δ Dx s₀) (w : 𝕂) (i : Fin 3) : Pwx m₁ m₂ m₃ :=
  if h : ∃ p, IsSepFactor S3 AF w Δ.card i p then h.choose else 1

theorem sepF_spec {AF : ActiveForm ED Δ Dx s₀} {w : 𝕂} (h : SepFactorExists S3 AF w) (i : Fin 3) :
    IsSepFactor S3 AF w Δ.card i (sepF S3 AF w i) := by
  classical
  unfold sepF
  rw [dif_pos (h i)]
  exact (h i).choose_spec

/-! ## the bridge to `SepHFactor` at a matched minimum -/

section bridge

variable {MM : MatchedMinimum m₁ m₂ m₃} {S3' : S3Data MM.T} {ED' : EigenData MM.T} {Δ' : Finset (Fin ED'.n)}
  {s' : Fin ED'.n}

theorem isSepFactor_MM (AF : ActiveForm ED' Δ' Dx s') (w : 𝕂) (d : ℕ) (i : Fin 3) (p : Pwx m₁ m₂ m₃) :
    IsSepFactor S3' AF w d i p ↔ Sep.IsSepFactor S3' AF w d i p := Iff.rfl

theorem sepFactorExists_MM (AF : ActiveForm ED' Δ' Dx s') (w : 𝕂) :
    SepFactorExists S3' AF w ↔ Sep.SepFactorExists S3' AF w := Iff.rfl

theorem sepConjAt_MM (d : ℕ) : SepConjAt S3' d ↔ Sep.SepConjAt S3' d := Iff.rfl

theorem sepF_MM (AF : ActiveForm ED' Δ' Dx s') (w : 𝕂) : sepF S3' AF w = Sep.sepF S3' AF w := rfl

end bridge

end TP

end Sep

end S45

end Circle
