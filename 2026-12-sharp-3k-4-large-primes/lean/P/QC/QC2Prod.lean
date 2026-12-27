import P.QC.OrbitTrace
import P.S45.TangentB
import P.S3.TangencyField

/-!
# QC/QC2Prod — the product formula at the quarter (step 1 of the field `orbit`)

Source: `w2-a6.tex` Lemma `lem:w2-tangency` (a)–(c) (l.521–595), available at `a = 1/4` by (I8) of `w3-setup.tex`
(l.156–163: Section `sec:w2-A6` up to `lem:w2-focaleq` verbatim) and `w3-orbit.tex` l.5–8.

* `QuarterTangency` (named input): for every quarter model, section 3 data `SD` and list `l`,
  `tangency` (B3.9(b)) for `f_l` (`S3.TangencyAt`, `lem:w2-tangency`(a), first sentence) and a point of maximal rank
  on `{f_l = 0}` (`S3.MaxRankOn`, `lem:w2-tangency`(a), second sentence). These are exactly the two hypotheses of
  `S3.tangency_field_of`.
* `quarter_dvd`: `f_l ∣ Σ_a ∂_a f_l · Y_a` for every polynomial kernel field (`lem:w2-tangency`(b)), from
  `S3.tangency_field_of` (irreducible ⇒ prime; Laurent-primitive ⇒ `f_l ∤ z`).
* `quarter_prodFormula`: the product formula `f_l(z,h) = f_l(z,x) ∏_s λ_s(h)^{m_{l,s}}` on `H` (`lem:w2-tangency`(c)),
  in the form of `QC.isQuarterActive_of_prod`, from `S45.tangent_b_core` (any trio).
-/

open MvPolynomial

noncomputable section

namespace Circle.QC2

variable {m₁ m₂ m₃ : ℕ}

/-- **named input (lem:w2-tangency (a) at the quarter)** -/
def QuarterTangency : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (l : Fin 3),
    _root_.S3.TangencyAt QM.T (SD.f l) l ∧ _root_.S3.MaxRankOn QM.T (SD.f l)

/-- the product formula on `H`, in the form of `QC.isQuarterActive_of_prod` -/
def ProdFormula (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (ED : EigenData QM.T)
    (mult : Fin 3 → Fin ED.n → ℕ) : Prop :=
  ∀ l, ∀ h ∈ Hgen QM.T, algebraMap _ (Kbar m₁ m₂ m₃)
      (MvPolynomial.eval₂ (algebraMap ℂ (Kzx m₁ m₂ m₃))
        (fun o => Option.elim o (genPt (none : ZX m₁ m₂ m₃)) h) (SD.f l)) =
    algebraMap _ (Kbar m₁ m₂ m₃) (algebraMap _ (Kzx m₁ m₂ m₃) (SD.f l)) *
      ∏ s, ED.lam s (toBar h) ^ mult l s

theorem f_prime {T : Trio m₁ m₂ m₃} (SD : S3Data T) (l : Fin 3) : Prime (SD.f l) :=
  (SD.hf l).2.1.prime

theorem f_not_dvd_z {T : Trio m₁ m₂ m₃} (SD : S3Data T) (l : Fin 3) :
    ¬ SD.f l ∣ (X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) := by
  intro h
  have hX : Irreducible (X none : MvPolynomial (ZX m₁ m₂ m₃) ℂ) := (MvPolynomial.prime_X).irreducible
  exact (SD.hf l).2.2.1.1 ((SD.hf l).2.1.dvd_symm hX h)

/-- **`lem:w2-tangency` (b) at the quarter**: every polynomial kernel field differentiates `f_l` into a multiple -/
theorem quarter_dvd (hT : QuarterTangency) (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T) (l : Fin 3)
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hY : PolyKernelField QM.T Y) :
    SD.f l ∣ ∑ a, pderiv (some a) (SD.f l) * Y a := by
  classical
  obtain ⟨hta, hmr⟩ := hT QM SD l
  have h := _root_.S3.tangency_field_of QM.T (f_prime SD l) (f_not_dvd_z SD l) l hta hmr Y hY
  have hsum : ∑ a, pderiv (some a) (SD.f l) * Y a =
      ∑ a ∈ Finset.univ.filter (fun a => listOf a = l), pderiv (some a) (SD.f l) * Y a := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · rfl
    · rw [QC.pderiv_onlyList (SD.hf l).1.1 ha, zero_mul]
  rw [hsum]; exact h

/-- **the product formula at the quarter** (`lem:w2-tangency` (c)) -/
theorem quarter_prodFormula (hT : QuarterTangency) (QM : QuarterModel m₁ m₂ m₃) (SD : S3Data QM.T)
    (ED : EigenData QM.T) : ∃ mult, ProdFormula QM SD ED mult := by
  classical
  have hn : ∀ l, ∃ n : Fin ED.n → ℕ, ∀ h ∈ Hgen QM.T, algebraMap _ (Kbar m₁ m₂ m₃) (evalAtVec (SD.f l) h) =
      polyBar (SD.f l) * ∏ s, ED.lam s (toBar h) ^ n s := fun l =>
    S45.tangent_b_core ED (SD.f l) (fun Y hY => quarter_dvd hT QM SD l Y hY) (SD.hf l).2.1.ne_zero
      (SD.hf l).2.2.2
  choose mult hmult using hn
  refine ⟨mult, fun l h hh => ?_⟩
  have := hmult l h hh
  simpa only [evalAtVec, MvPolynomial.aeval_def, polyBar] using this

end Circle.QC2
