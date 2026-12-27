import P.QC.QC2Integral
import P.QC.QC2CPBlock

/-!
# QC/QC2CPChain — frozen statements of steps 1–3 of `lem:w3-cp` (w3-orbit.tex l.224–263) and the glue to `QuarterCP`

Statements only (NOT proved here), in the tree's encodings (`Hgen`, `EigenData`, `galOrbit`, `psiK`, `Fp`, `FT`,
`plk`/`cEmb`/Pfaffians, `compQ`), and the proved glue.

Notation of the source: `p = p_H = dim H`, `2r = rank ω`, `Ψ` the `p`-vector with coordinates
`Ψ_I = ± Pf(ω_{Iᶜ}) / (z − 1)^{r−1}`, `C = ⟨ℓ_1 ∧ … ∧ ℓ_p, Ψ⟩`, `C₀ = ∏ C^σ` (`b₀` factors),
`𝖥(P) = (T^{QB₀}/∏_{ξ∈𝒮}(T − ξ))^{b₀} C₀(T^Q, G(T)ᵗP)`.

Encoding.
* `Ψ = κ · w_1 ∧ … ∧ w_p` for a `ℂ(z,x)`-basis `w` of `H` (`IsPsiNorm`: `κ · plk(w)_I (z−1)^{r−1} = ± Pf(ω_{Iᶜ})`, the
  sign per coordinate as in `PfPluckerHyp`; this fixes `κ` up to one sign, which is irrelevant below), so
  `C = κ · det(ℓ_{t i}(w_j))` (`cFactor`), independent of `w`.
* `C₀` is a product of `b₀` factors `cFactor` over tuples `t j` of INACTIVE eigenforms (`∉ galOrbit ED i₀`) which is
  an element `c₀ ≠ 0` of `ℂ(z,x)` (the source takes the Galois translates of one factor, with repetitions; any
  Galois-stable family of tuples serves, e.g. all tuples with nonzero determinant).
* homogeneity (l.230–232): for every `c ≠ 0` the automorphism `x ↦ c x` of `ℂ(z,x)` multiplies `c₀` by
  `c^{b₀(r−p)}`. (Implicit in the source: the scaling preserves the inactive set. Reason: `ℂ^×` acts on the finite
  set of Galois orbits of eigenforms and has no proper subgroup of finite index.)
* `𝒮 = {ζ^k : k < Q/4}` (`evL_subst_G`), `Q B₀ = ∑_a ⌈Q b_a⌉` (`CPRel`).
* `M(0)`, `M(∞)`: block diagonal with the companion matrices `QC.compQ l` at the starts / ends (`blockM`);
  `𝖥(M(·)ᵗP) = χ 𝖥(P)` is `SemiInv` (the substitution `P_a ↦ ∑_{a'} M_{a'a} P_{a'}` of `ℂ(P)`).
* the group fact in GROUP form (`GroupClosureCP`, named hypothesis; thm:w3-blocks(a), cor:w3-joint-companion,
  l.245–247 and l.253–256): blocks `B : β` with `k B` lists `<` count `b B`, coordinates `P' = S P` indexed by
  `Var k b`, and every closed subgroup of `GL` containing `M(0)ᵗ`, `M(∞)ᵗ` contains the elements acting in the
  coordinates `P'` by `g ∈ ∏_B SU(b B)` simultaneously on the lists of a block. (To be matched with the group-form
  closure statement of the block-A argument when it is frozen; `QC.QuarterGroupInput` is the tensor form and is not
  what l.245–247 use.)

Chain (each a `Prop`, statement only):
* `CPStep1` — l.228–232: `p < r`, the norm `c₀ ≠ 0`, homogeneous of degree `b₀(r − p)`;
* `CPStep2` — l.233–238: `𝖥 ∈ ℂ(P)` (`CPRel`), from `QC2.QuarterIntegral` and the window/zeros of `Ψ` (`lem:w3-detH`);
* `CPStep2h` — l.238: homogeneity of `𝖥` in `P` from that of `c₀`;
* `CPStep3` — l.240–243: `T ↦ qT` and the limits at `0`, `∞`: `SemiInv 𝖥 M(0)`, `SemiInv 𝖥 M(∞)`;
* `CPStep123` — the output of steps 1–3;
* `CPStep4a` — l.243–247, 253–256: closed stabiliser + `GroupClosureCP` + coordinates `P'`: `N, D` homogeneous of
  different degrees with `StabSU N D`.

Proved here (compiles, standard axioms): `quarterCP_of_steps` (all frozen steps ⇒ `QuarterCP`), `quarterCP_of` (`CPStep123`, `Nonempty (S3Data QM.T)`, `GroupClosureCP`,
`CPStep4a`, `CPStep4` ⇒ `QuarterCP`) and `cpStep123_of` (`CPStep1`, `CPStep2`, `CPStep2h`, `CPStep3` ⇒ `CPStep123`).
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Circle.QC2.CP

variable {m₁ m₂ m₃ : ℕ}

local notation "Lp" => LaurentPolynomial (Fp m₁ m₂ m₃)
local notation "Kz" => Kzx m₁ m₂ m₃
local notation "FTT" => FT m₁ m₂ m₃
local notation "Fq" => Fp m₁ m₂ m₃
local notation "𝕂" => Kbar m₁ m₂ m₃
local notation "ι" => Idx m₁ m₂ m₃

/-! ## substitutions -/

/-- `θ` is the automorphism `x ↦ c x` of `ℂ(z,x)` (fixing `z` and the constants) -/
def ScalesX (c : ℂ) (θ : Kz →+* Kz) : Prop :=
  (∀ a : ℂ, θ (algebraMap ℂ Kz a) = algebraMap ℂ Kz a) ∧
    θ (genPt (none : ZX m₁ m₂ m₃)) = genPt (none : ZX m₁ m₂ m₃) ∧
    ∀ v : ι, θ (genPt (some v : ZX m₁ m₂ m₃)) = algebraMap ℂ Kz c * genPt (some v : ZX m₁ m₂ m₃)

/-- `θ` is the substitution `P ↦ Mᵗ P` of `ℂ(P)`: `P_a ↦ ∑_{a'} M_{a'a} P_{a'}` -/
def SubstP (M : Matrix ι ι ℂ) (θ : Fq →+* Fq) : Prop :=
  (∀ a : ℂ, θ (algebraMap ℂ Fq a) = algebraMap ℂ Fq a) ∧
    ∀ a : ι, θ (pvec a) = ∑ a', algebraMap ℂ Fq (M a' a) * pvec a'

/-- `F(Mᵗ P) = χ F(P)` with a constant `χ ≠ 0` -/
def SemiInv (F : Fq) (M : Matrix ι ι ℂ) : Prop :=
  ∃ χ : ℂ, χ ≠ 0 ∧ ∃ θ : Fq →+* Fq, SubstP M θ ∧ θ F = algebraMap ℂ Fq χ * F

/-- `F(c P) = c^d F(P)` -/
def HomogP (F : Fq) (d : ℕ) : Prop :=
  ∀ c : ℂ, c ≠ 0 → ∃ θ : Fq →+* Fq, SubstP (c • (1 : Matrix ι ι ℂ)) θ ∧ θ F = algebraMap ℂ Fq (c ^ d) * F

/-- `M(0)` (`pt = startOf`) and `M(∞)` (`pt = endOf`): block diagonal over the lists, companion blocks -/
def blockM (pt : ι → ℝ) : Matrix ι ι ℂ :=
  fun a' a => if h : listOf a' = listOf a then QC.compQ (listOf a) pt ⟨a', h⟩ ⟨a, rfl⟩ else 0

/-! ## step 1: the norm -/

/-- `κ` normalises `w_1 ∧ … ∧ w_p` to `Ψ`: `κ · plk(w)_I · (z − 1)^{r−1} = ± Pf(ω_{Iᶜ})` -/
def IsPsiNorm (T : Trio m₁ m₂ m₃) {p : ℕ} (r : ℕ) (κ : Kz) (w : Fin p → ι → Kz) : Prop :=
  ∀ (I : {I : Finset ι // I.card = p}) (hI : I.1ᶜ.card = 2 * r),
    κ * QC.plk w I * (genPt (none : ZX m₁ m₂ m₃) - 1) ^ (r - 1) =
        Matrix.pf ((omegaGen T).submatrix (QC.cEmb I.1 hI) (QC.cEmb I.1 hI)) ∨
      κ * QC.plk w I * (genPt (none : ZX m₁ m₂ m₃) - 1) ^ (r - 1) =
        -Matrix.pf ((omegaGen T).submatrix (QC.cEmb I.1 hI) (QC.cEmb I.1 hI))

/-- `C = ⟨ℓ_{t 1} ∧ … ∧ ℓ_{t p}, Ψ⟩ = κ · det(ℓ_{t i}(w_j))` -/
def cFactor {T : Trio m₁ m₂ m₃} (ED : EigenData T) {p : ℕ} (κ : Kz) (w : Fin p → ι → Kz)
    (t : Fin p → Fin ED.n) : 𝕂 :=
  algebraMap Kz 𝕂 κ * (Matrix.of fun i j : Fin p => ED.lam (t i) (toBar (w j))).det

/-- the data of the norm `c₀ = ∏_j C_{t j}` (`b₀` factors over tuples of inactive eigenforms) -/
def NormData {T : Trio m₁ m₂ m₃} (ED : EigenData T) (i₀ : Fin ED.n) (p r b₀ : ℕ) (κ : Kz)
    (w : Fin p → ι → Kz) (t : Fin b₀ → Fin p → Fin ED.n) (c₀ : Kz) : Prop :=
  twoR T = 2 * r ∧ p + 2 * r = Fintype.card ι ∧ LinearIndependent Kz w ∧
    Submodule.span Kz (Set.range w) = Hgen T ∧ IsPsiNorm T r κ w ∧
    (∀ j i, t j i ∉ galOrbit ED i₀) ∧ algebraMap Kz 𝕂 c₀ = ∏ j, cFactor ED κ w (t j) ∧ c₀ ≠ 0

/-- **step 1** (l.228–232; statement): if `𝒰 = 0` then `p < r` and there is a norm `c₀ ≠ 0` with `b₀ ≥ 1` factors,
homogeneous of degree `b₀ (r − p)` in `x` -/
def CPStep1 : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (ED : EigenData QM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → IsPolarOn ED (Hgen QM.T) i₀ →
    quarterU ED (galOrbit ED i₀) = ⊥ →
    ∃ (p r b₀ : ℕ) (κ : Kzx m₁ m₂ m₃) (w : Fin p → Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)
      (t : Fin b₀ → Fin p → Fin ED.n) (c₀ : Kzx m₁ m₂ m₃),
      NormData ED i₀ p r b₀ κ w t c₀ ∧ p < r ∧ 0 < b₀ ∧
      ∀ c : ℂ, c ≠ 0 → ∃ θ : Kzx m₁ m₂ m₃ →+* Kzx m₁ m₂ m₃, ScalesX c θ ∧
        θ c₀ = algebraMap ℂ (Kzx m₁ m₂ m₃) (c ^ (b₀ * (r - p))) * c₀

/-! ## step 2: `𝖥 ∈ ℂ(P)` -/

/-- `𝖥 · (∏_{ξ ∈ 𝒮}(T − ξ))^{b₀} = c₀(T^Q, G(T)ᵗP) · T^{b₀ Q B₀}` in `ℂ(P)(T)`, `𝒮 = {ζ^k : k < Q/4}` -/
def CPRel (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l) (c₀ : Kz) (b₀ : ℕ)
    (F : Fq) : Prop :=
  algebraMap Lp FTT (LaurentPolynomial.C F) *
      algebraMap Lp FTT (∏ k ∈ Finset.range (Q / 4),
        (LaurentPolynomial.T 1 - LaurentPolynomial.C (algebraMap ℂ Fq (zeta Q ^ k)))) ^ b₀ =
    psiK QM Q hG c₀ *
      algebraMap Lp FTT (LaurentPolynomial.T (∑ a : ι, ⌈(Q : ℝ) * QM.T.startOf a⌉)) ^ b₀

/-- **step 2** (l.233–238; statement; to be proved from `QC2.QuarterIntegral` and the window and zeros of the
Pfaffians, `lem:w3-detH`): for all large admissible `Q` the function `𝖥` is independent of `T` -/
def CPStep2 : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (_SD : S3Data QM.T) (ED : EigenData QM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → IsPolarOn ED (Hgen QM.T) i₀ →
    ∀ (p r b₀ : ℕ) (κ : Kzx m₁ m₂ m₃) (w : Fin p → Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)
      (t : Fin b₀ → Fin p → Fin ED.n) (c₀ : Kzx m₁ m₂ m₃), NormData ED i₀ p r b₀ κ w t c₀ →
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q → ∀ hG : (∀ l, QC.ListGrid QM Q l),
      ∃ F : Fp m₁ m₂ m₃, CPRel QM Q hG c₀ b₀ F

/-- **step 2, homogeneity** (l.238; statement): `𝖥` is homogeneous in `P` of the degree of `c₀` in `x`
(`x = G(T)ᵗP` is linear in `P`) -/
def CPStep2h : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)
    (c₀ : Kzx m₁ m₂ m₃) (b₀ n : ℕ) (F : Fp m₁ m₂ m₃), CPRel QM Q hG c₀ b₀ F →
    (∀ c : ℂ, c ≠ 0 → ∃ θ : Kzx m₁ m₂ m₃ →+* Kzx m₁ m₂ m₃, ScalesX c θ ∧
        θ c₀ = algebraMap ℂ (Kzx m₁ m₂ m₃) (c ^ n) * c₀) →
    HomogP F n

/-! ## step 3: `T ↦ qT` and the limits -/

/-- **step 3** (l.240–243; statement): for all large admissible `Q`, a `T`-independent `𝖥 ≠ 0` of the form `CPRel`
(any `c₀ ≠ 0` in `ℂ(z,x)`) satisfies `𝖥(M(0)ᵗP) = χ₀ 𝖥(P)` and `𝖥(M(∞)ᵗP) = χ_∞ 𝖥(P)` -/
def CPStep3 : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃),
    ∃ q₀ Q₀ : ℕ, 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q → ∀ hG : (∀ l, QC.ListGrid QM Q l),
      ∀ (c₀ : Kzx m₁ m₂ m₃) (b₀ : ℕ) (F : Fp m₁ m₂ m₃), c₀ ≠ 0 → CPRel QM Q hG c₀ b₀ F →
        SemiInv F (blockM QM.T.startOf) ∧ SemiInv F (blockM QM.T.endOf)

/-- **the output of steps 1–3**: if `𝒰 = 0` there is `𝖥 ∈ ℂ(P)`, nonzero, homogeneous of positive degree,
semi-invariant under `M(0)ᵗ` and `M(∞)ᵗ` -/
def CPStep123 : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (_SD : S3Data QM.T) (ED : EigenData QM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ i₀ : Fin ED.n, ED.d i₀ = 1 → IsPolarOn ED (Hgen QM.T) i₀ →
    quarterU ED (galOrbit ED i₀) = ⊥ →
    ∃ (F : Fp m₁ m₂ m₃) (d : ℕ), F ≠ 0 ∧ 0 < d ∧ HomogP F d ∧
      SemiInv F (blockM QM.T.startOf) ∧ SemiInv F (blockM QM.T.endOf)

/-! ## the group hypothesis in group form, and step 4a -/

/-- the matrix of the block action `actM g` in the coordinates `Var k b` -/
def blockElt {β : Type} [Fintype β] {k b : β → ℕ} [DecidableEq (Var k b)]
    (g : ∀ B, Matrix (Fin (b B)) (Fin (b B)) ℂ) : Matrix (Var k b) (Var k b) ℂ :=
  Matrix.of fun u v => actM g (Pi.single v 1) u

/-- **named hypothesis, group form** (thm:w3-blocks(a), cor:w3-joint-companion; l.245–247, 253–256): there are
blocks `B : β` with `k B` lists, `k B < b B`, and coordinates `P' = S P` indexed by `Var k b`, such that every closed
subgroup of `GL` containing `M(0)ᵗ` and `M(∞)ᵗ` contains the elements which act in the coordinates `P'` by
`g ∈ ∏_B SU(b B)`, simultaneously on the lists of a block -/
def GroupClosureCP (QM : QuarterModel m₁ m₂ m₃) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (k b : β → ℕ), (∀ B, k B < b B) ∧
    ∃ (e : ι ≃ Var k b) (S : Matrix ι ι ℂ), IsUnit S.det ∧
      ∀ 𝒢 : Subgroup (Matrix.GeneralLinearGroup ι ℂ), IsClosed (𝒢 : Set (Matrix.GeneralLinearGroup ι ℂ)) →
        (∀ u : Matrix.GeneralLinearGroup ι ℂ, (u : Matrix ι ι ℂ) = (blockM QM.T.startOf).transpose → u ∈ 𝒢) →
        (∀ u : Matrix.GeneralLinearGroup ι ℂ, (u : Matrix ι ι ℂ) = (blockM QM.T.endOf).transpose → u ∈ 𝒢) →
        ∀ g : ∀ B, Matrix (Fin (b B)) (Fin (b B)) ℂ, (∀ B, g B ∈ Matrix.specialUnitaryGroup (Fin (b B)) ℂ) →
          ∀ u : Matrix.GeneralLinearGroup ι ℂ,
            (u : Matrix ι ι ℂ) = S⁻¹ * (by classical exact (blockElt g).submatrix e e) * S → u ∈ 𝒢

/-- **step 4a** (l.243–247, 253–256; statement): the stabiliser `{g | 𝖥(gP)𝖥(P') = 𝖥(gP')𝖥(P)}` is a closed
subgroup containing `M(0)ᵗ`, `M(∞)ᵗ`; with `GroupClosureCP` and the coordinates `P'`, `𝖥 = N/D` with `N`, `D`
homogeneous of different degrees and `StabSU N D` -/
def CPStep4a : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (F : Fp m₁ m₂ m₃) (d : ℕ), F ≠ 0 → 0 < d → HomogP F d →
    SemiInv F (blockM QM.T.startOf) → SemiInv F (blockM QM.T.endOf) → GroupClosureCP QM →
    ∃ (β : Type) (_ : Fintype β) (k b : β → ℕ) (_ : ∀ B, k B < b B) (N D : MvPolynomial (Var k b) ℂ) (a e : ℕ),
      N ≠ 0 ∧ D ≠ 0 ∧ a ≠ e ∧
      (∀ (c : ℂ) (x : Var k b → ℂ), eval (c • x) N = c ^ a * eval x N) ∧
      (∀ (c : ℂ) (x : Var k b → ℂ), eval (c • x) D = c ^ e * eval x D) ∧ StabSU N D

/-! ## glue -/

/-- **`lem:w3-cp` from the frozen steps** -/
theorem quarterCP_of (h123 : CPStep123)
    (hSD : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), Nonempty (S3Data QM.T))
    (hGr : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), GroupClosureCP QM) (h4a : CPStep4a)
    (h4 : ∀ {β : Type} [Fintype β] {k b : β → ℕ} (hk : ∀ B, k B < b B), CPStep4 hk) : QuarterCP := by
  intro m₁ m₂ m₃ QM ED hd i₀ hd1 hpol hU
  obtain ⟨SD⟩ := hSD QM
  obtain ⟨F, d, hF, hd0, hH, h0, hinf⟩ := h123 QM SD ED hd i₀ hd1 hpol hU
  obtain ⟨β, _, k, b, hk, N, D, a, e, hN, hD, hae, hNh, hDh, hS⟩ := h4a QM F d hF hd0 hH h0 hinf (hGr QM)
  exact hae (cp_final_SU hk (h4 hk) N D hN hD a e hNh hDh hS)

/-- **the output of steps 1–3 from the single steps** -/
theorem cpStep123_of (h1 : CPStep1) (h2 : CPStep2) (h2h : CPStep2h) (h3 : CPStep3) : CPStep123 := by
  intro m₁ m₂ m₃ QM SD ED hd i₀ hd1 hpol hU
  obtain ⟨p, r, b₀, κ, w, t, c₀, hND, hpr, hb₀, hhom⟩ := h1 QM ED hd i₀ hd1 hpol hU
  obtain ⟨q₂, Q₂, hq₂, H2⟩ := h2 QM SD ED hd i₀ hd1 hpol p r b₀ κ w t c₀ hND
  obtain ⟨q₃, Q₃, hq₃, H3⟩ := h3 QM
  obtain ⟨q₁, hq₁, HG⟩ := QC.exists_listGrid QM
  have hc₀ : c₀ ≠ 0 := hND.2.2.2.2.2.2.2
  have hq123 : 0 < q₁ * q₂ * q₃ := by positivity
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℕ, Q = q₁ * q₂ * q₃ * (Q₂ + Q₃ + 1) := ⟨_, rfl⟩
  have hQpos : 0 < Q := by rw [hQdef]; positivity
  have : NeZero Q := ⟨hQpos.ne'⟩
  have hd1' : q₁ ∣ Q := ⟨q₂ * q₃ * (Q₂ + Q₃ + 1), by rw [hQdef]; ring⟩
  have hd2' : q₂ ∣ Q := ⟨q₁ * q₃ * (Q₂ + Q₃ + 1), by rw [hQdef]; ring⟩
  have hd3' : q₃ ∣ Q := ⟨q₁ * q₂ * (Q₂ + Q₃ + 1), by rw [hQdef]; ring⟩
  have hle : Q₂ + Q₃ + 1 ≤ Q := by
    rw [hQdef]; exact Nat.le_mul_of_pos_left _ hq123
  have hG : ∀ l, QC.ListGrid QM Q l := HG Q ⟨hQpos, hd1'⟩
  obtain ⟨F, hF⟩ := H2 Q ⟨hQpos, hd2'⟩ (by omega) hG
  obtain ⟨h0, hinf⟩ := H3 Q ⟨hQpos, hd3'⟩ (by omega) hG c₀ b₀ F hc₀ hF
  refine ⟨F, b₀ * (r - p), ?_, Nat.mul_pos hb₀ (by omega), h2h QM Q hG c₀ b₀ _ F hF hhom, h0, hinf⟩
  rintro rfl
  have hrel := hF
  unfold CPRel at hrel
  rw [map_zero, map_zero, zero_mul] at hrel
  have hT : algebraMap (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)
      (LaurentPolynomial.T (∑ a : Idx m₁ m₂ m₃, ⌈(Q : ℝ) * QM.T.startOf a⌉)) ≠ 0 := by
    intro h
    have h' := (IsFractionRing.injective (LaurentPolynomial (Fp m₁ m₂ m₃)) (FT m₁ m₂ m₃)) (h.trans (map_zero _).symm)
    have := congrArg (fun f : LaurentPolynomial (Fp m₁ m₂ m₃) =>
      f * LaurentPolynomial.T (-(∑ a : Idx m₁ m₂ m₃, ⌈(Q : ℝ) * QM.T.startOf a⌉))) h'
    simp only [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, zero_mul] at this
    exact one_ne_zero this
  rcases mul_eq_zero.1 hrel.symm with h | h
  · exact hc₀ ((psiK QM Q hG).injective (h.trans (map_zero _).symm))
  · exact hT ((pow_eq_zero_iff (Nat.pos_iff_ne_zero.1 hb₀)).1 h)

/-- **`lem:w3-cp` from the frozen steps 1–3, 4a** (the block-`SL` step is proved: `cpStep4`) -/
theorem quarterCP_of_steps (h1 : CPStep1) (h2 : CPStep2) (h2h : CPStep2h) (h3 : CPStep3)
    (hSD : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), Nonempty (S3Data QM.T))
    (hGr : ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃), GroupClosureCP QM) (h4a : CPStep4a) : QuarterCP :=
  quarterCP_of (cpStep123_of h1 h2 h2h h3) hSD hGr h4a (fun hk => cpStep4 hk)

end Circle.QC2.CP

#print axioms Circle.QC2.CP.quarterCP_of
#print axioms Circle.QC2.CP.cpStep123_of
#print axioms Circle.QC2.CP.quarterCP_of_steps
