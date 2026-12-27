import P.S45.SepFacConj
import P.S45.SepFacOne

/-!
# S45/SepFacMain — the frozen statement `SepConjAt` from the two sentences of the paper's proof

**`sepConjAt_of_logDer`**: on an orbit `Δ` with `w^{|Δ|} = z`, if every list has an irreducible factor `p` of
`f_i(w^{|Δ|}, x)` and a set `𝒴` of polynomial kernel fields with `LogDerOn` (P1, w2-a7.tex l.781–782) and `SepOn`
(P2, l.783–785), then `SepConjAt S3 Δ.card` (the frozen row (2) of `SepHFactor`). P1 and P2 are not proved here.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {MM : MatchedMinimum m₁ m₂ m₃} {S3 : S3Data MM.T} {ED : EigenData MM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s₀ : Fin ED.n}

/-- **`SepConjAt` from P1 and P2** -/
theorem sepConjAt_of_logDer (hDx : PdExt Dx) (horb : ED.IsOrbit ↑Δ) (hs₀ : s₀ ∈ Δ) {w : 𝕂}
    (hw : w ^ Δ.card = polyBar (X none))
    (h : ∀ i : Fin 3, ∃ (p : Pwx m₁ m₂ m₃) (𝒴 : Set (Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃)),
      Irreducible p ∧ p ∣ coverSubst Δ.card (S3.f i) ∧ (∀ Y ∈ 𝒴, fieldK Y ∈ Hgen MM.T) ∧
        LogDerOn ED s₀ w i p 𝒴 ∧ SepOn ED Δ 𝒴) :
    SepConjAt S3 Δ.card :=
  sepConjAt_of_one S3 (Finset.card_pos.2 ⟨s₀, hs₀⟩) fun i => by
    obtain ⟨p, 𝒴, hp, hdvd, h𝒴, hlog, hsep⟩ := h i
    exact ⟨p, hp, hdvd, rot_not_assoc hDx horb hs₀ hw hp.ne_zero h𝒴 hlog hsep⟩

/-- the same for the chosen factors `sepF` of a normalized root -/
theorem sepConjAt_of_sepF (hDx : PdExt Dx) (horb : ED.IsOrbit ↑Δ) (hs₀ : s₀ ∈ Δ)
    {AF : ActiveForm ED Δ Dx s₀} {w : 𝕂} (hw : w ^ Δ.card = polyBar (X none))
    (hfac : SepFactorExists S3 AF w)
    (h : ∀ i : Fin 3, ∃ 𝒴 : Set (Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃),
      (∀ Y ∈ 𝒴, fieldK Y ∈ Hgen MM.T) ∧ LogDerOn ED s₀ w i (sepF S3 AF w i) 𝒴 ∧ SepOn ED Δ 𝒴) :
    SepConjAt S3 Δ.card :=
  sepConjAt_of_logDer hDx horb hs₀ hw fun i => by
    obtain ⟨𝒴, h𝒴, hlog, hsep⟩ := h i
    exact ⟨_, 𝒴, (sepF_spec hfac i).1, (sepF_spec hfac i).2.1, h𝒴, hlog, hsep⟩

end Sep

end S45

end Circle
