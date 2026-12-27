import P.S3.DegreeGlue

/-!
# S3/DegreeSteps — steps 2–6 of the degree argument (w2-a6 l.941–955) and the glue to `SectionVanish`

Everything is on the `T`-line in the parameter frame: `IK.phi : ℂ[p][T^±] → K_T` (`T ↦ T`, `p ↦ G^{-ᵀ}x`), so
that the field of a section is `phi (YL sec)`, a Laurent polynomial in `T` with coefficients in `ℂ[p]`.
`f = fSec T Q c sec` is the orbit coefficient `c_j` at the field of the section `sec`.

Named statements (NOT proved here), in the order of the source:
* step 2, `JacDivides` (l.943–946): `Π_Λ(Z; Y_sec) ∣ χ(dY_sec)`, `dY_sec = (∂YL/∂p) G^{-ᵀ}` (Jacobian in `x`);
* step 3, `Step3At` (l.946–948, "coefficients in `ℂ(T)[p]`", and the poles of `G^{-ᵀ}`):
  `f · (det G)^E ∈ ℂ[p][T^±]`, `det G = phi Dg`, `Dg = det G0T ∈ ℂ[T^±]` (no claim on where `det G` vanishes);
* step 4, `Step4SAt` (l.950–953, over `𝒮`, the hypothesis `OrbIntegral` of `DegreeAt`): `f` regular at `T_n`,
  `n ∈ 𝒮`; it rests on the identification `ChartAtTn` (stated below, shared with the polar statement (ii));
  `Step4BAt` (l.949–950, band): `(T − T_n)^j f` regular at `T_n`, `n` in the band;
  `Step4OAt` (l.946–948: "on `Ω'`, and at every point where the parameter-frame field is regular"): `f` regular at
  every `u ≠ 0` that is not a `T_n` of `𝒮` or of the band (only roots of `Dg` matter, elsewhere it is step 3);
* step 5, `OrdBound` (l.946–948, `T = 0`, `∞`): for `f (det G)^E = phi P`, the exponents of `P` are `≥` the
  lowest of `Dg^E` (regular at `0`) and `≤` the highest of `Dg^E` plus `C − jk` (order `≥ jk − C` at `∞`), `C`
  independent of `Q` and `k`;
* step 6, `PoleCount` (l.953–955): a function with these properties and `jL + C < jk` is `0`.

Proved here (compiles, standard axioms): `secVanish_of_steps` (`SectionVanish` from steps 3, 4S, 4O, 4B, 5, 6),
`degreeInput_of_steps` (`DegreeInput` from steps 1 and 3–6). Step 2 is the input of step 3 and `ChartAtTn` the
input of `Step4SAt`; they are stated, not used by the glue.
-/

open MvPolynomial Circle S3 S3.PV

noncomputable section

namespace S3.O15

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "KTT" => Trio.KT m₁ m₂ m₃
local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "LP" => LaurentPolynomial (MvPolynomial (Idx m₁ m₂ m₃) ℂ)

/-! ## the parameter frame -/

/-- `IK.phi` for the pattern closed, closed, open -/
abbrev phiQ (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] : LP →+* KTT := IK.phi T Q clO

theorem zeta_ne_zero' (Q : ℕ) : zeta Q ≠ 0 := Complex.exp_ne_zero _

/-- `ζ^n` as a unit -/
def zU (Q n : ℕ) : ℂˣ := Units.mk0 (zeta Q ^ n) (pow_ne_zero _ (zeta_ne_zero' Q))

/-- evaluation `T ↦ u` -/
def evalU (u : ℂˣ) : LP →+* Rp :=
  LaurentPolynomial.eval₂ (RingHom.id Rp) (Units.map (algebraMap ℂ Rp).toMonoidHom u)

/-- `f` is regular at `T = u` in the parameter frame -/
def PRegAt (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (u : ℂˣ) (f : KTT) : Prop :=
  ∃ N D : LP, f * phiQ T Q D = phiQ T Q N ∧ evalU u D ≠ 0

/-- `T − w` -/
def lin (w : ℂ) : LP := LaurentPolynomial.T 1 - LaurentPolynomial.C (algebraMap ℂ Rp w)

/-- the points of `𝒮` -/
def sPts (T : Trio m₁ m₂ m₃) (Q L : ℕ) : Finset ℕ := Finset.Icc 1 (⌊T.A.mass * Q⌋₊ - L)

/-- `det G` over `ℂ[p][T^±]` (`Dg = det G0T`, `G0T = Gᵀ` over `ℂ[T^±]`) -/
def Dg (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] : LP := Orb.κ (Orb.G0T T Q clO).det

/-! ## the statements of steps 2–6 -/

/-- the Jacobian of `YL sec` in `p` -/
def JacP (sec : Idx m₁ m₂ m₃ → ℤ → Rp) (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) LP := fun a b =>
  ∑ u ∈ T.digitsOfArc Q clO a, LaurentPolynomial.C (MvPolynomial.pderiv b (sec a u)) * LaurentPolynomial.T u

/-- the Jacobian of the field of `sec` in `x`: `(∂YL/∂p) G^{-ᵀ}` -/
def JacX (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (sec : Idx m₁ m₂ m₃ → ℤ → Rp) :
    Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) KTT :=
  (JacP sec T Q).map (phiQ T Q) * ((T.Gmat Q clO).transpose)⁻¹

/-- **step 2** (w2-a6 l.943–946 with Lemma `w2-inker`, last part): for an extension `ψ̄ : K̄ → \overline{K_T}` of
`ψ_Q`, the orbit polynomial at the field of a section divides the characteristic polynomial of its Jacobian -/
def JacDividesAt (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (dF L Q : ℕ) [NeZero Q]
    (k : ℕ) : Prop :=
  ∀ ψb : Kb →+* AlgebraicClosure KTT,
    (∀ y : K, ψb (algebraMap K Kb y) = algebraMap KTT (AlgebraicClosure KTT) (IK.psiQ Q y)) →
    ∀ s, ∀ sec ∈ MM.T.GammaSet S3.Rsp Q clO L dF k,
      (∏ t ∈ orbitFinset ED s, (Polynomial.X - Polynomial.C (∑ a, algebraMap KTT (AlgebraicClosure KTT)
          (MM.T.fieldX Q clO sec a) * ψb (ED.lam t (Pi.single a 1))))) ∣
        (JacX MM.T Q sec).charpoly.map (algebraMap KTT (AlgebraicClosure KTT))

/-- **step 3**: `f` has poles only at `0` and at the zeros of `det G` (`f Z^E ∈ ℂ[p][T^±]`) -/
def Step3At (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (dF L Q : ℕ) [NeZero Q]
    (k : ℕ) : Prop :=
  ∀ s j, 1 ≤ j → j ≤ ED.n → ∀ c, CoeffPoly ED s j c → ∀ sec ∈ MM.T.GammaSet S3.Rsp Q clO L dF k,
    ∃ (E : ℕ) (P : LP), fSec MM.T Q c sec * phiQ MM.T Q (Dg MM.T Q ^ E) = phiQ MM.T Q P

/-- **step 4 over `𝒮`**: for an orbit integral on every regular section of `𝒰`, `f` is regular at every `T_n`,
`n ∈ 𝒮` -/
def Step4SAt (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (dF L Q : ℕ) [NeZero Q]
    (k : ℕ) : Prop :=
  ∀ s, OrbIntegral ED (MM.T.posPlane S3.Rsp Q clO L dF k) s → ∀ j, 1 ≤ j → j ≤ ED.n → ∀ c, CoeffPoly ED s j c →
    ∀ sec ∈ MM.T.GammaSet S3.Rsp Q clO L dF k, ∀ n ∈ sPts MM.T Q L,
      PRegAt MM.T Q (zU Q n) (fSec MM.T Q c sec)

/-- **step 4 at the band**: pole order at most `j` -/
def Step4BAt (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (dF L Q : ℕ) [NeZero Q]
    (k : ℕ) : Prop :=
  ∀ s j, 1 ≤ j → j ≤ ED.n → ∀ c, CoeffPoly ED s j c → ∀ sec ∈ MM.T.GammaSet S3.Rsp Q clO L dF k,
    ∀ n ∈ IK.band MM.T Q L,
      PRegAt MM.T Q (zU Q n) (phiQ MM.T Q (lin (zeta Q ^ n)) ^ j * fSec MM.T Q c sec)

/-- **step 4 elsewhere** (`Ω'` and the other points): `f` regular at every `u ≠ 0` other than the `T_n` of `𝒮`
and of the band -/
def Step4OAt (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) (dF L Q : ℕ) [NeZero Q]
    (k : ℕ) : Prop :=
  ∀ s j, 1 ≤ j → j ≤ ED.n → ∀ c, CoeffPoly ED s j c → ∀ sec ∈ MM.T.GammaSet S3.Rsp Q clO L dF k,
    ∀ u : ℂˣ, (∀ n ∈ sPts MM.T Q L ∪ IK.band MM.T Q L, (u : ℂ) ≠ zeta Q ^ n) →
      PRegAt MM.T Q u (fSec MM.T Q c sec)

/-- **step 5**: regular at `T = 0`, order `≥ jk − C` at `T = ∞`, with `C` independent of `Q` and `k` -/
def OrdBound (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) : Prop :=
  ∀ dF L q₀ : ℕ, 0 < q₀ → 2 * m₃ + 1 ≤ L → ∃ C : ℕ, ∀ η : ℝ, 0 < η → ∃ Q₁ : ℕ,
    ∀ Q, ∀ [NeZero Q], Q₁ ≤ Q → Admissible q₀ Q → IK.QInt MM.T Q → ∀ k : ℕ, η * Q ≤ k →
      MM.T.GammaSpan S3.Rsp Q clO L dF (k - ⌈η * Q⌉₊) = MM.T.GammaSpan S3.Rsp Q clO L dF k →
      MM.T.posPlane S3.Rsp Q clO L dF k ≠ ⊥ →
      ∀ s j, 1 ≤ j → j ≤ ED.n → ∀ c, CoeffPoly ED s j c → ∀ sec ∈ MM.T.GammaSet S3.Rsp Q clO L dF k,
        ∀ (E : ℕ) (P : LP), fSec MM.T Q c sec * phiQ MM.T Q (Dg MM.T Q ^ E) = phiQ MM.T Q P →
          (∀ e : ℤ, P.coeff e ≠ 0 → ∃ e₁, (Dg MM.T Q ^ E).coeff e₁ ≠ 0 ∧ e₁ ≤ e) ∧
          (∀ e : ℤ, P.coeff e ≠ 0 → ∃ e₂, (Dg MM.T Q ^ E).coeff e₂ ≠ 0 ∧ e + j * k ≤ e₂ + C)

/-- **step 6** (the pole count): `f (det G)^E = phi P`, `f` regular at every `u ≠ 0` outside the band, poles of
order `≤ j` at the band (at most `L` points), the exponent window of `P` that of `Dg^E` shrunk by `jk − C` at the
top, and `jL + C < jk` force `f = 0` -/
def PoleCount : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (L : ℕ), IK.QInt T Q →
    (∀ a, (T.digitsOfArc Q clO a).Nonempty) →
    ∀ (f : Trio.KT m₁ m₂ m₃) (j E C k : ℕ) (P : LaurentPolynomial (MvPolynomial (Idx m₁ m₂ m₃) ℂ)), 1 ≤ j →
      f * phiQ T Q (Dg T Q ^ E) = phiQ T Q P →
      (∀ u : ℂˣ, (∀ n ∈ IK.band T Q L, (u : ℂ) ≠ zeta Q ^ n) → PRegAt T Q u f) →
      (∀ n ∈ IK.band T Q L, PRegAt T Q (zU Q n) (phiQ T Q (lin (zeta Q ^ n)) ^ j * f)) →
      (∀ e : ℤ, P.coeff e ≠ 0 → ∃ e₁, (Dg T Q ^ E).coeff e₁ ≠ 0 ∧ e₁ ≤ e) →
      (∀ e : ℤ, P.coeff e ≠ 0 → ∃ e₂, (Dg T Q ^ E).coeff e₂ ≠ 0 ∧ e + j * k ≤ e₂ + C) →
      j * L + C < j * k → f = 0

/-- **the identification of the `T`-line at `T_n` (`n ∈ 𝒮`) with the `(s,v,t)` chart** (the input of `Step4SAt`;
w2-a6 l.862–866 and l.950–951; shared with the polar statement's clause (ii)): an embedding `j_n : K_T → Ω` over
`ψ_Q` (so `j_n(T)^Q = z`), such that (I1) the field of every section of `Γ(k)` is a `V`-integral combination of
regular sections of `𝒰` (the lattice of `𝓕` at `T_n` is the chart lattice), and (I2) a function of
`ℂ[p][T^±][1/det G]` whose image is integral is regular at `T_n` (the two valuations agree; Lemma `w2-inputs`(b)) -/
def ChartAtTn (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (dF L Q : ℕ) [NeZero Q] (k n : ℕ) : Prop :=
  ∃ jn : KTT →+* Ω m₁ m₂ m₃, (∀ y : K, jn (IK.psiQ Q y) = κz y) ∧
    (∀ sec ∈ MM.T.GammaSet S3.Rsp Q clO L dF k, ∃ (r : ℕ) (β : Fin r → Ω m₁ m₂ m₃)
        (Ys : Fin r → Idx m₁ m₂ m₃ → Kst m₁ m₂ m₃), (∀ i, val (β i) ≤ 1) ∧
        (∀ i, RegSecE (MM.T.posPlane S3.Rsp Q clO L dF k) (Ys i)) ∧
        (fun a => jn (MM.T.fieldX Q clO sec a)) = ∑ i, β i • fun a => φ (Ys i a)) ∧
    (∀ (g : KTT) (E : ℕ) (P : LP), g * phiQ MM.T Q (Dg MM.T Q ^ E) = phiQ MM.T Q P → val (jn g) ≤ 1 →
      PRegAt MM.T Q (zU Q n) g)

/-! ## frames for steps 3 and 4 -/

def Step3 (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) : Prop :=
  GapFrame MM S3.Rsp (fun dF L Q _ k => Step3At MM S3 ED dF L Q k)

def Step4S (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) : Prop :=
  GapFrame MM S3.Rsp (fun dF L Q _ k => Step4SAt MM S3 ED dF L Q k)

def Step4O (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) : Prop :=
  GapFrame MM S3.Rsp (fun dF L Q _ k => Step4OAt MM S3 ED dF L Q k)

def Step4B (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) : Prop :=
  GapFrame MM S3.Rsp (fun dF L Q _ k => Step4BAt MM S3 ED dF L Q k)

def JacDivides (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T) : Prop :=
  GapFrame MM S3.Rsp (fun dF L Q _ k => JacDividesAt MM S3 ED dF L Q k)

/-- the identification at every point of `𝒮`, at every gap frame -/
def ChartIdent (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) : Prop :=
  GapFrame MM S3.Rsp (fun dF L Q _ k => ∀ n ∈ sPts MM.T Q L, ChartAtTn MM S3 dF L Q k n)

/-! ## the glue -/

/-- **`SectionVanish` from steps 3–6** -/
theorem secVanish_of_steps {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
    (h3 : Step3 MM S3 ED) (h4S : Step4S MM S3 ED) (h4O : Step4O MM S3 ED) (h4B : Step4B MM S3 ED)
    (h5 : OrdBound MM S3 ED) (h6 : PoleCount) : SectionVanish MM S3 ED := by
  intro dF L q₀ hq hL η hη
  obtain ⟨C, hC⟩ := h5 dF L q₀ hq hL
  obtain ⟨Q₃, hQ₃⟩ := h3 dF L q₀ hq hL η hη
  obtain ⟨Q₄, hQ₄⟩ := h4S dF L q₀ hq hL η hη
  obtain ⟨Q₄', hQ₄'⟩ := h4B dF L q₀ hq hL η hη
  obtain ⟨Q₄o, hQ₄o⟩ := h4O dF L q₀ hq hL η hη
  obtain ⟨Q₅, hQ₅⟩ := hC η hη
  obtain ⟨Qb, hQb⟩ := Orb.exists_big MM.T
  set Qη : ℕ := ⌈((L : ℝ) + C + 1) / η⌉₊
  refine ⟨max (max (max Q₃ Q₄) (max Q₄' Q₅)) (max Qb (max Qη Q₄o)), fun Q _ hQ hA hI k hk hg hne => ?_⟩
  have le1 : ∀ {a b c : ℕ}, max a b ≤ c → a ≤ c := fun h => le_trans (le_max_left _ _) h
  have le2 : ∀ {a b c : ℕ}, max a b ≤ c → b ≤ c := fun h => le_trans (le_max_right _ _) h
  have hQ3 : Q₃ ≤ Q := le1 (le1 (le1 hQ))
  have hQ4 : Q₄ ≤ Q := le2 (le1 (le1 hQ))
  have hQ4' : Q₄' ≤ Q := le1 (le2 (le1 hQ))
  have hQ5 : Q₅ ≤ Q := le2 (le2 (le1 hQ))
  have hQb' : Qb ≤ Q := le1 (le2 hQ)
  have hQη : Qη ≤ Q := le1 (le2 (le2 hQ))
  have hQ4o : Q₄o ≤ Q := le2 (le2 (le2 hQ))
  have hdig : ∀ a, (MM.T.digitsOfArc Q clO a).Nonempty :=
    Orb.digits_nonempty MM.T Q clO hI (hQb Q hQb')
  have hkL : (L : ℝ) + C + 1 ≤ k := by
    have h1 : ((L : ℝ) + C + 1) / η ≤ Q := (Nat.le_ceil _).trans (Nat.cast_le.2 hQη)
    rw [div_le_iff₀ hη] at h1
    linarith
  have hkL' : L + C + 1 ≤ k := by exact_mod_cast hkL
  intro s hint j hj1 hjn c hc sec hsec
  obtain ⟨E, P, hEP⟩ := hQ₃ Q hQ3 hA hI k hk hg hne s j hj1 hjn c hc sec hsec
  obtain ⟨hP0, hPinf⟩ := hQ₅ Q hQ5 hA hI k hk hg hne s j hj1 hjn c hc sec hsec E P hEP
  have hreg : ∀ u : ℂˣ, (∀ n ∈ IK.band MM.T Q L, (u : ℂ) ≠ zeta Q ^ n) →
      PRegAt MM.T Q u (fSec MM.T Q c sec) := by
    intro u hu
    by_cases hS : ∃ n ∈ sPts MM.T Q L, (u : ℂ) = zeta Q ^ n
    · obtain ⟨n, hn, hun⟩ := hS
      have : u = zU Q n := Units.ext hun
      rw [this]; exact hQ₄ Q hQ4 hA hI k hk hg hne s hint j hj1 hjn c hc sec hsec n hn
    · push_neg at hS
      refine hQ₄o Q hQ4o hA hI k hk hg hne s j hj1 hjn c hc sec hsec u fun n hn => ?_
      rcases Finset.mem_union.1 hn with h | h
      exacts [hS n h, hu n h]
  refine h6 MM.T Q L hI hdig _ j E C k P hj1 hEP hreg
    (hQ₄' Q hQ4' hA hI k hk hg hne s j hj1 hjn c hc sec hsec) hP0 hPinf ?_
  calc j * L + C ≤ j * L + j * C := by have : C ≤ j * C := Nat.le_mul_of_pos_left _ hj1; omega
    _ < j * L + j * C + j := by omega
    _ = j * (L + C + 1) := by ring
    _ ≤ j * k := Nat.mul_le_mul_left _ hkL'

/-- steps 3–6, quantified -/
def StepsInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
    (∀ s, 1 ≤ ED.d s) → Step3 MM S3 ED ∧ Step4S MM S3 ED ∧ Step4O MM S3 ED ∧ Step4B MM S3 ED ∧
      OrdBound MM S3 ED

/-- **`DegreeInput` from steps 1, 3, 4 (`𝒮`, elsewhere, band), 5, 6** -/
theorem degreeInput_of_steps (h1 : CoeffPolyInput) (h345 : StepsInput) (h6 : PoleCount) : DegreeInput :=
  degreeInput_of_sec h1 fun MM S3 ED hd =>
    let ⟨a, b, c, d, e⟩ := h345 MM S3 ED hd
    secVanish_of_steps a b c d e h6

end S3.O15
