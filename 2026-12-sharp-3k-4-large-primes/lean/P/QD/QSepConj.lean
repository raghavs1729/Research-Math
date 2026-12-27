import P.QD.QSepPinned
import P.S3.Chart5SepP2

/-!
# QD/QSepConj — `F_conj` at the quarter from (P1) and (P2)

Paper: w2-a7.tex `prop:w2-sep` (d) l.762–765, proof l.783–785 ("by (P1) the conjugates of `F_i` have the derivatives
`λ_s(Y)` …, and two members of `Δ` agreeing on the fields are equal, `lem:w2-polar`"); at the quarter `prop:w3-sep`
(w3-norm.tex l.201–211: (d) "proved there from … the polar calculation").

* `q_sepConjAt_of_one`, `q_sepConjAt_of_logDer`: `sepConjAt_of_one`, `sepConjAt_of_logDer` (SepFacOne,
  SepFacMain) over any trio (they read nothing of `MM` but `MM.T`), conclusion `TP.SepConjAt`.
* **`q_F_conj`**: for `inp : QSepInputsNC` at a quarter orbit with a polar pair at `quarterU` and all `d ≥ 1`, the field
  `F_conj` of `QSepExtraIn` for `inp.F`, from (P1) `q_logDerOn_pinned` on `posFields (quarterU ED Δ)` and (P2) the spectral argument's
  `sepOn_of_polarAt` (generic).
-/

open MvPolynomial

noncomputable section

namespace Circle.QD

open S45 S45.Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

section generic

variable {T : Trio m₁ m₂ m₃} {S3 : S3Data T} {ED : EigenData T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s₀ : Fin ED.n}

theorem q_sepConjAt_of_one (S3 : S3Data T) {d : ℕ} (hd : 0 < d)
    (h : ∀ i : Fin 3, ∃ p : Pwx m₁ m₂ m₃, Irreducible p ∧ p ∣ coverSubst d (S3.f i) ∧
      ∀ j < d, ∀ k < d, j ≠ k → ¬ Associated (rot (zetaPow d j) p) (rot (zetaPow d k) p)) :
    TP.SepConjAt S3 d := by
  intro i q hq hqd j hj k hk hjk hass
  obtain ⟨p, hp, hpd, hconj⟩ := h i
  obtain ⟨c, hc, heq⟩ := cover_norm hd (S3.hf i).2.1 hp hpd hconj
  rw [heq] at hqd
  have hqp := hq.prime
  rcases hqp.dvd_or_dvd hqd with h1 | h1
  · exact hq.not_isUnit (isUnit_of_dvd_unit h1 ((IsUnit.mk0 c hc).map C))
  · obtain ⟨j₀, -, hj₀⟩ := hqp.exists_mem_finset_dvd h1
    have hirr : Irreducible (rot (zetaPow d j₀) p) :=
      (MulEquiv.irreducible_iff (rotEquiv (zetaPow d j₀) (zetaPow_ne d j₀))).2 hp
    have hqa : Associated q (rot (zetaPow d j₀) p) := hq.associated_of_dvd hirr hj₀
    have key : ∀ n, Associated (rot (zetaPow d n) q) (rot (zetaPow d ((n + j₀) % d)) p) := by
      intro n
      have h2 : Associated (rot (zetaPow d n) q) (rot (zetaPow d n) (rot (zetaPow d j₀) p)) :=
        hqa.map (rotEquiv (zetaPow d n) (zetaPow_ne d n))
      have e : rot (zetaPow d n) (rot (zetaPow d j₀) p) = rot (zetaPow d ((n + j₀) % d)) p := by
        rw [rot_rot_mul]
        congr 1
        rw [zetaPow_eq d n, zetaPow_eq d j₀, zetaPow_eq d ((n + j₀) % d), ← pow_add,
          pow_eq_pow_mod _ (zetaPow_primitive hd).pow_eq_one]
      rw [← e]; exact h2
    have h3 := ((key j).symm.trans hass).trans (key k)
    have hne : (j + j₀) % d ≠ (k + j₀) % d := by
      intro e
      have e' : j + j₀ ≡ k + j₀ [MOD d] := e
      exact hjk (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' _ e') hj hk)
    exact hconj _ (Nat.mod_lt _ hd) _ (Nat.mod_lt _ hd) hne h3

/-- **`SepConjAt` from P1 and P2**, over any trio -/
theorem q_sepConjAt_of_logDer (hDx : PdExt Dx) (horb : ED.IsOrbit ↑Δ) (hs₀ : s₀ ∈ Δ) {w : 𝕂}
    (hw : w ^ Δ.card = polyBar (X none))
    (h : ∀ i : Fin 3, ∃ (p : Pwx m₁ m₂ m₃) (𝒴 : Set (Idx m₁ m₂ m₃ → Pwx m₁ m₂ m₃)),
      Irreducible p ∧ p ∣ coverSubst Δ.card (S3.f i) ∧ (∀ Y ∈ 𝒴, fieldK Y ∈ Hgen T) ∧
        LogDerOn ED s₀ w i p 𝒴 ∧ SepOn ED Δ 𝒴) :
    TP.SepConjAt S3 Δ.card :=
  q_sepConjAt_of_one S3 (Finset.card_pos.2 ⟨s₀, hs₀⟩) fun i => by
    obtain ⟨p, 𝒴, hp, hdvd, h𝒴, hlog, hsep⟩ := h i
    exact ⟨p, hp, hdvd, rot_not_assoc hDx horb hs₀ hw hp.ne_zero h𝒴 hlog hsep⟩

end generic

variable {QM : QuarterModel m₁ m₂ m₃} {S3 : S3Data QM.T} {ED : EigenData QM.T}
  {Δ : Finset (Fin ED.n)} {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- **`F_conj` at the quarter** (the field of `QSepExtraIn`, for `inp.F` and `d = |Δ|`) -/
theorem q_F_conj (hd1 : ∀ s, 1 ≤ ED.d s) (hΔ : IsQuarterActive QM S3 ED Δ) (hDx : PdExt Dx)
    (hpol : _root_.S3.PolarAt QM.T S3.Rsp (quarterU ED Δ))
    (hA : QTangentGraph QM S3 ED Δ) (hL : QActiveGraph QM S3 ED Δ) (hE : QTangentEAt ED Δ)
    (hW : QNormCount1 QM S3 ED Δ) (inp : QSepInputsNC QM S3 ED Δ Dx) :
    ∀ l, ∀ i < Δ.card, ∀ j < Δ.card, i ≠ j →
      ¬ Associated (rot (zetaPow Δ.card i) (inp.F l)) (rot (zetaPow Δ.card j) (inp.F l)) := by
  have hsep : SepOn ED Δ (posFields (quarterU ED Δ)) :=
    _root_.S3.P2.sepOn_of_polarAt hd1 (quarterU_le_Hgen ED Δ) hΔ.2.2.2.1 hΔ.1 hpol
  have hconj : TP.SepConjAt S3 Δ.card := q_sepConjAt_of_logDer hDx hΔ.1 inp.hs₀ inp.hw fun i =>
    ⟨inp.F i, posFields (quarterU ED Δ), (inp.hF i).1, (inp.hF i).2.1,
      fun Y hY => quarterU_le_Hgen ED Δ hY, q_logDerOn_pinned hΔ hDx hA hL hE hW inp i, hsep⟩
  exact fun l => hconj l _ (inp.hF l).1 (inp.hF l).2.1

end Circle.QD
