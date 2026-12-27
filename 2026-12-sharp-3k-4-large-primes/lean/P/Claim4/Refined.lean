import P.Claim4.Assembly

/-!
# Claim (4) with `g` pinned down (secondsections.md l.27–69, l.170–241)

`Claim4Inputs` (Assembly.lean) leaves `g` a free natural number. Here `g` is the number of the source:
`Trio.gGen T` is `Trio.gNum` (the simultaneous-zero test of l.27–55) at the generic point `(x, p) = (genE4, genPt)`
over the **same** field `ℂ(x)` as `b_E` in `Claim4Stmt`. This point is generic for the test: `M₀ = ι_x S + ι_p J`
and the directions depend on `p` only through its list sums `u(p)` (`J` vanishes on `E`), and `genPt ↦ (genE4, u(genPt))`
is an invertible linear change of the variables, so `(genE4, u(genPt))` is the generic point of `E × ℂ³`.

`Trio.LeafFacts T` are the response-leaf facts used at l.59–63: a subspace `K_x` with `D = E + K_x`,
`S(x, E, K_x) = 0` and `S(v, H, K_x) = 0` for `v ∈ E`, `H = ker (ι_x S|_{E×E})`. (In responseleaves.md, l.44–70,
`K_x` is the kernel of `ι_x (S − J_{L_x})`, in the increment-zero case; it maps onto the three sums and the
adjustment `J_{L_x}` vanishes when two arguments are zero-sum.)

`Claim4Data T`: the inputs with `g := gGen T`, `b`, `b_E` the numbers of `Claim4Stmt`; `bE_le_g` is not an input any
more: it is proved from `leaf` (`Trio.bE_le_gGen`, Claim4/Leaf.lean).
-/

noncomputable section

namespace Circle

variable {m₁ m₂ m₃ : ℕ}

/-- the field `ℂ(x)` of `b_E` -/
abbrev KE (m₁ m₂ m₃ : ℕ) := GenField (Idx m₁ m₂ m₃) ℂ

/-- the generic point of `E` as an element of `E` -/
def xE : ESp (KE m₁ m₂ m₃) m₁ m₂ m₃ := ⟨genE4, genE4_mem⟩

namespace Trio

variable (T : Trio m₁ m₂ m₃)

/-- `b_D` at the generic point (as in `Claim4Stmt`) -/
def bGen : ℕ :=
  T.bD (genPt (none : Option (Idx m₁ m₂ m₃)) : GenField (Option (Idx m₁ m₂ m₃)) ℂ) (fun v => genPt (some v))

/-- `b_E` at the generic point (as in `Claim4Stmt`) -/
def bEGen : ℕ := T.bE (xE : ESp (KE m₁ m₂ m₃) m₁ m₂ m₃)

/-- **`g`**: the simultaneous-zero test at the generic point `(genE4, genPt)` -/
def gGen : ℕ := T.gNum (xE : ESp (KE m₁ m₂ m₃) m₁ m₂ m₃) (genPt : Idx m₁ m₂ m₃ → KE m₁ m₂ m₃)

/-- **the response-leaf facts** at the generic point (secondsections.md l.59–63) -/
def LeafFacts : Prop :=
  ∃ Kx : Submodule (KE m₁ m₂ m₃) (Idx m₁ m₂ m₃ → KE m₁ m₂ m₃),
    zeroSum ⊔ Kx = ⊤ ∧
    (∀ e ∈ (zeroSum : Submodule (KE m₁ m₂ m₃) _), ∀ k ∈ Kx, tri T.Sexp genE4 e k = 0) ∧
    ∀ v ∈ (zeroSum : Submodule (KE m₁ m₂ m₃) _), ∀ h ∈ (zeroSum : Submodule (KE m₁ m₂ m₃) _),
      (∀ e ∈ (zeroSum : Submodule (KE m₁ m₂ m₃) _), tri T.Sexp genE4 h e = 0) →
      ∀ k ∈ Kx, tri T.Sexp v h k = 0

end Trio

/-- the inputs of claim (4) with `g`, `b`, `b_E` the numbers of the source -/
structure Claim4Data (T : Trio m₁ m₂ m₃) where
  /-- the response-leaf facts (responseleaves.md) -/
  leaf : T.LeafFacts
  /-- l.169–173: rank of the divided quadratic coefficient at a root `≤` generic rank -/
  g_le_b : T.gGen ≤ T.bGen
  /-- auxiliary dimension -/
  N : ℕ
  N_pos : 0 < N
  /-- admissible grid orders -/
  S : Set ℕ
  S_unbounded : ∀ M : ℕ, ∃ Q ∈ S, M ≤ Q
  /-- `n_L + n_R` at grid order `Q` -/
  n : ℕ → ℕ
  /-- inequality (6), l.199–212 -/
  six : ∃ C : ℝ, ∀ Q ∈ S, (N : ℝ) * Q * (2 * (4 * T.A.mass - 1) + ((T.bGen : ℝ) - T.gGen) * T.A.mass) - C ≤ n Q
  /-- l.214–228 -/
  upper : ∃ C : ℝ, ∀ Q ∈ S, (n Q : ℝ) ≤ N * Q * T.A.mass + C
  /-- l.230–241 with quarter/rankcheck.md -/
  count : T.gGen = T.bGen → T.bEGen < T.gGen → ∃ C : ℝ, ∀ Q ∈ S, (n Q : ℝ) ≤ C

end Circle
