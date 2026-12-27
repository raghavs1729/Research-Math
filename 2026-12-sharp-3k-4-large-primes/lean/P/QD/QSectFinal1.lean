import P.QD.QSectGrid
import P.QD.QSectWin
import P.QD.QSectKBC

/-!
# QD/QSectFinal1 — FT-side steps of the assembly of `QuarterSectionY0P`

* `exists_y0`: `deg 𝒰_Q ≥ 0` (`DegNonneg`) and `𝒰 ≠ 0` give a nonzero Laurent vector of the substituted `𝒰` in the
  windows `[B_a, E_a]` (`windowSection`).
* `gridKer`: `grid` for a subspace given by equations (`kerBaseChange`).
-/

open MvPolynomial Circle Circle.QC S3

noncomputable section

namespace Circle.QSect

variable {m₁ m₂ m₃ : ℕ}

local notation "Lp" => LaurentPolynomial (Fp m₁ m₂ m₃)
local notation "FTT" => FT m₁ m₂ m₃
local notation "Kz" => Kzx m₁ m₂ m₃
local notation "SZ" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

theorem exists_y0 (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, QC.ListGrid QM Q l)
    (U : Submodule Kz (Idx m₁ m₂ m₃ → Kz)) (hU : U ≠ ⊥)
    (hdeg : DegNonneg QM.T Q {Y | (fun a => algebraMap SZ Kz (Y a)) ∈ U}) :
    ∃ y₀ : Idx m₁ m₂ m₃ → Lp, y₀ ≠ 0 ∧
      (fun a => algebraMap Lp FTT (y₀ a)) ∈ QC2.substSpan (QC2.psiK QM Q hG) U ∧
      ∀ a, ∀ e ∈ (y₀ a).coeff.support,
        ⌈(Q : ℝ) * QM.T.startOf a⌉ ≤ e ∧ e ≤ ⌊(Q : ℝ) * QM.T.endOf a⌋ := by
  classical
  obtain ⟨r, w, hspan, hind, -, hdegc⟩ := hdeg
  have hSpanW : Submodule.span FTT (Set.range fun (j : Fin r) (a : Idx m₁ m₂ m₃) => algebraMap Lp FTT (w j a)) =
      QC2.substSpan (QC2.psiK QM Q hG) U := hspan.trans (QBun.substSpan_eq QM Q hG U).symm
  have hr : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    subst hr0
    have hbot : QC2.substSpan (QC2.psiK QM Q hG) U = ⊥ := by
      rw [← hSpanW]; simp
    apply hU
    rw [Submodule.eq_bot_iff]
    intro h hh
    have hm : QC2.vmap (QC2.psiK QM Q hG) h ∈ QC2.substSpan (QC2.psiK QM Q hG) U :=
      Submodule.subset_span ⟨h, hh, rfl⟩
    rw [hbot, Submodule.mem_bot] at hm
    funext a
    have := congrFun hm a
    exact (QC2.psiK QM Q hG).injective (by simpa [QC2.vmap] using this)
  obtain ⟨I₀, hI₀⟩ := exists_minor (fun (j : Fin r) (a : Idx m₁ m₂ m₃) => algebraMap Lp FTT (w j a)) hind
  have hpl : ∀ I : {I : Finset (Idx m₁ m₂ m₃) // I.card = r},
      algebraMap Lp FTT (pl w I) = (Matrix.of fun j k : Fin r =>
        algebraMap Lp FTT (w j (I.1.equivFin.symm (k.cast I.2.symm)))).det := by
    intro I; rw [pl, RingHom.map_det]; rfl
  have hne : ∃ I : {I : Finset (Idx m₁ m₂ m₃) // I.card = r}, pl w I ≠ 0 := by
    refine ⟨I₀, fun h => hI₀ ?_⟩
    have := hpl I₀
    rw [h, map_zero] at this
    exact this.symm
  obtain ⟨g, ⟨a₁, ha₁⟩, hwin⟩ := windowSection (Fp m₁ m₂ m₃) (Idx m₁ m₂ m₃) r hr w
    (fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉) (fun a => ⌊(Q : ℝ) * QM.T.endOf a⌋) hne
    (fun I I' hI hI' => hdegc I I' hI hI')
  refine ⟨fun a => ∑ j, g j * w j a, fun h => ha₁ (congrFun h a₁), ?_, hwin⟩
  rw [← hSpanW]
  have e : (fun a => algebraMap Lp FTT (∑ j, g j * w j a)) =
      ∑ j, algebraMap Lp FTT (g j) • (fun a => algebraMap Lp FTT (w j a)) := by
    funext a
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]; rfl
  rw [e]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- `grid` for a subspace given by polynomial equations -/
theorem gridKer (QM : QuarterModel m₁ m₂ m₃) (h22 : QC.QuarterGroupInput QM) :
    ∃ (η : ℝ) (q₀ Q₀ : ℕ), 0 < η ∧ 0 < q₀ ∧ ∀ Q, ∀ [NeZero Q], Admissible q₀ Q → Q₀ ≤ Q →
      ∀ hG : (∀ l, QC.ListGrid QM Q l),
      ∀ (t : ℕ) (n : Fin t → Idx m₁ m₂ m₃ → SZ) (𝒱 : Submodule Kz (Idx m₁ m₂ m₃ → Kz)),
      (∀ h : Idx m₁ m₂ m₃ → Kz, (∀ i, ∑ a, algebraMap SZ Kz (n i a) * h a = 0) → h ∈ 𝒱) →
      𝒱 ≤ Hgen QM.T → (∀ Y', RegSecE 𝒱 Y' → ∀ l, RegRed (usumE Y' l) 0) →
      ∀ k : ℕ, (k : ℝ) ≤ η * Q →
      ∀ y : Idx m₁ m₂ m₃ → Lp, (∀ i, ∑ a, QC.sigmaH QM.T Q (n i a) * y a = 0) →
        (∀ a, ∀ e ∈ (y a).coeff.support,
          ⌈(Q : ℝ) * QM.T.startOf a⌉ ≤ e ∧ e ≤ ⌊(Q : ℝ) * QM.T.endOf a⌋ + k) →
        ∃ g : Lp, ∀ a, y a = g * QC2.gvec QM Q QC2.pvec a := by
  classical
  obtain ⟨η, q₀, Q₀, hη, hq₀, H⟩ := grid QM h22
  refine ⟨η, q₀, Q₀, hη, hq₀, fun Q _ hadm hQ hG t n 𝒱 h𝒱 hle hred k hk y hy hwin => ?_⟩
  refine H Q hadm hQ hG 𝒱 hle hred k hk y ?_ hwin
  have hk' := kerBaseChange Kz FTT (QC2.psiK QM Q hG) (Idx m₁ m₂ m₃) t
    (fun i a => algebraMap SZ Kz (n i a)) (fun a => algebraMap Lp FTT (y a)) (fun i => by
      have := congrArg (algebraMap Lp FTT) (hy i)
      rw [map_sum, map_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [QC2.psiK_alg, map_mul])
  refine Submodule.span_mono ?_ hk'
  rintro _ ⟨h, hh, rfl⟩
  exact ⟨h, h𝒱 h hh, rfl⟩

end Circle.QSect
