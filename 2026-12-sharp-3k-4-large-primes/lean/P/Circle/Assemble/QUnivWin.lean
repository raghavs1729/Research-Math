import P.Circle.Assemble.QWinFrame
import P.Circle.Assemble.QXTight
import P.QD.QSectFinal1

/-!
# Circle/Assemble/QUnivWin — a window section of `𝒰_Q` that is not a multiple of `x(T)`

`exists_win_nonGx`: if `deg 𝒰_Q ≥ 0` (`DegNonneg`) and `𝒰` holds two non-proportional vectors, then for every `k`
there is a Laurent vector of the substituted `𝒰` in the windows `[B_a, E_a + k]` that is not `h · x(T)` for any
`h ∈ FT`. Proof: the reduced frame (`windowFrame`: rows `u_j` with levels `d_j`, `∑ d ≤ 0`, independent); `r ≥ 2`
(two non-proportional vectors); `j₁` of least level. If a second row has level `≤ k`, two independent window rows
cannot both be multiples of `x`. Otherwise `d_{j₁} < 0`, and `u_{j₁} = h x` is excluded by `xTight` twice (`h`
constant, and `h T^{-d}` constant).
-/

open MvPolynomial Circle Circle.QC

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3200000

namespace CirclePlan.Assemble.QNG

variable {m₁ m₂ m₃ : ℕ}

local notation "Lp" => LaurentPolynomial (Fp m₁ m₂ m₃)
local notation "Fq" => Fp m₁ m₂ m₃
local notation "FTT" => FT m₁ m₂ m₃
local notation "Kz" => Kzx m₁ m₂ m₃
local notation "SZ" => _root_.MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- all `2 × 2` minors of `(v, w)` vanish -/
def Prop2 {F : Type*} [CommRing F] {ι : Type*} (v w : ι → F) : Prop := ∀ a b, v a * w b = v b * w a

theorem prop2_of_map {F G : Type*} [CommRing F] [CommRing G] (f : F →+* G) (hf : Function.Injective f) {ι : Type*}
    (v w : ι → F) (h : Prop2 (fun a => f (v a)) (fun a => f (w a))) : Prop2 v w :=
  fun a b => hf (by simpa only [map_mul] using h a b)

/-- rows with a nonzero Plücker coordinate are independent over `FT` -/
theorem rows_indep {r : ℕ} (u : Fin r → Idx m₁ m₂ m₃ → Lp) (I : {I : Finset (Idx m₁ m₂ m₃) // I.card = r})
    (hI : QSect.pl u I ≠ 0) (c : Fin r → FTT) (hc : ∀ a, ∑ j, c j * algebraMap Lp FTT (u j a) = 0) : c = 0 := by
  classical
  set M : Matrix (Fin r) (Fin r) FTT :=
    Matrix.of fun j k => algebraMap Lp FTT (u j (I.1.equivFin.symm (k.cast I.2.symm))) with hM
  have hdet : M.det ≠ 0 := by
    have e : M.det = algebraMap Lp FTT (QSect.pl u I) := by rw [QSect.pl, RingHom.map_det]; rfl
    rw [e]
    exact fun h0 => hI (IsFractionRing.injective Lp FTT (h0.trans (map_zero _).symm))
  refine Matrix.eq_zero_of_vecMul_eq_zero hdet ?_
  funext k
  simp only [Matrix.vecMul, dotProduct, hM, Matrix.of_apply, Pi.zero_apply]
  exact hc _

/-- the non-`g x` predicate at the Laurent level -/
def NotGX (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (y : Idx m₁ m₂ m₃ → Lp) : Prop :=
  ∀ h : FTT, ∃ a, algebraMap Lp FTT (y a) ≠ h * algebraMap Lp FTT (QC2.gvec QM Q QC2.pvec a)

theorem toLaurent_eq_C_of_deg0 {K : Type*} [Field K] (q : Polynomial K) (hq : q.natDegree ≤ 0) :
    Polynomial.toLaurent q = LaurentPolynomial.C (q.coeff 0) := by
  rw [Polynomial.eq_C_of_natDegree_le_zero hq, Polynomial.toLaurent_C, Polynomial.coeff_C_zero]

/-- **a window section not proportional to `x(T)`** -/
theorem exists_win_nonGx (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l)
    (U : Submodule Kz (Idx m₁ m₂ m₃ → Kz))
    (hdeg : DegNonneg QM.T Q {Y | (fun a => algebraMap SZ Kz (Y a)) ∈ U})
    (Y1 Y2 : Idx m₁ m₂ m₃ → Kz) (h1 : Y1 ∈ U) (h2 : Y2 ∈ U) (hnp : ¬ Prop2 Y1 Y2) (k : ℕ) :
    ∃ y : Idx m₁ m₂ m₃ → Lp, (fun a => algebraMap Lp FTT (y a)) ∈ QC2.substSpan (QC2.psiK QM Q hG) U ∧
      (∀ a, ∀ e ∈ (y a).coeff.support,
        ⌈(Q : ℝ) * QM.T.startOf a⌉ ≤ e ∧ e ≤ ⌊(Q : ℝ) * QM.T.endOf a⌋ + k) ∧ NotGX QM Q y := by
  classical
  obtain ⟨r, w, hspan, hind, -, hdegc⟩ := hdeg
  set W : Fin r → Idx m₁ m₂ m₃ → FTT := fun j a => algebraMap Lp FTT (w j a) with hW
  have hSpanW : Submodule.span FTT (Set.range W) = QC2.substSpan (QC2.psiK QM Q hG) U :=
    hspan.trans (QBun.substSpan_eq QM Q hG U).symm
  have hcomb : ∀ g : Fin r → Lp, (fun a => algebraMap Lp FTT (∑ j, g j * w j a)) ∈
      QC2.substSpan (QC2.psiK QM Q hG) U := by
    intro g
    rw [← hSpanW]
    have e : (fun a => algebraMap Lp FTT (∑ j, g j * w j a)) = ∑ j, algebraMap Lp FTT (g j) • W j := by
      funext a
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]; rfl
    rw [e]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  -- `r ≥ 2`
  have hcoef : ∀ Y ∈ U, ∃ c : Fin r → FTT, QC2.vmap (QC2.psiK QM Q hG) Y = ∑ j, c j • W j := by
    intro Y hY
    have hm : QC2.vmap (QC2.psiK QM Q hG) Y ∈ Submodule.span FTT (Set.range W) := by
      rw [hSpanW]; exact Submodule.subset_span ⟨Y, hY, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun FTT).1 hm |>.imp fun c hc => hc.symm
  have hr2 : 2 ≤ r := by
    by_contra hlt
    push Not at hlt
    obtain ⟨c1, hc1⟩ := hcoef Y1 h1
    obtain ⟨c2, hc2⟩ := hcoef Y2 h2
    apply hnp
    refine prop2_of_map (QC2.psiK QM Q hG) (QC2.psiK QM Q hG).injective Y1 Y2 fun a b => ?_
    have e1 : ∀ a, (QC2.psiK QM Q hG) (Y1 a) = (∑ j, c1 j • W j) a := fun a => congrFun hc1 a
    have e2 : ∀ a, (QC2.psiK QM Q hG) (Y2 a) = (∑ j, c2 j • W j) a := fun a => congrFun hc2 a
    simp only [e1, e2]
    interval_cases r
    · simp
    · simp only [Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul]; ring
  have hr0 : 0 < r := by omega
  -- the reduced frame
  obtain ⟨I₀, hI₀⟩ := QSect.exists_minor (fun (j : Fin r) (a : Idx m₁ m₂ m₃) => algebraMap Lp FTT (w j a)) hind
  have hpl : ∀ I : {I : Finset (Idx m₁ m₂ m₃) // I.card = r},
      algebraMap Lp FTT (QSect.pl w I) = (Matrix.of fun j k : Fin r =>
        algebraMap Lp FTT (w j (I.1.equivFin.symm (k.cast I.2.symm)))).det := by
    intro I; rw [QSect.pl, RingHom.map_det]; rfl
  have hne : ∃ I : {I : Finset (Idx m₁ m₂ m₃) // I.card = r}, QSect.pl w I ≠ 0 := by
    refine ⟨I₀, fun h => hI₀ ?_⟩
    have := hpl I₀
    rw [h, map_zero] at this
    exact this.symm
  set B : Idx m₁ m₂ m₃ → ℤ := fun a => ⌈(Q : ℝ) * QM.T.startOf a⌉ with hB
  set E : Idx m₁ m₂ m₃ → ℤ := fun a => ⌊(Q : ℝ) * QM.T.endOf a⌋ with hE
  obtain ⟨u, d, hgu, hlo, hhi, hS, I, hI⟩ := windowFrame hr0 w B E hne (fun I I' hI hI' => hdegc I I' hI hI')
  have humem : ∀ j, (fun a => algebraMap Lp FTT (u j a)) ∈ QC2.substSpan (QC2.psiK QM Q hG) U := by
    intro j
    obtain ⟨g, hg⟩ := hgu j
    rw [hg]; exact hcomb g
  have hune : ∀ j, ¬ ∀ a, algebraMap Lp FTT (u j a) = 0 := by
    intro j hz
    apply hI
    refine QSect.pl_row_zero u j (fun a => ?_) I
    exact IsFractionRing.injective Lp FTT ((hz a).trans (map_zero _).symm)
  have hwin : ∀ j, d j ≤ k → ∀ a, ∀ e ∈ (u j a).coeff.support, B a ≤ e ∧ e ≤ E a + k := by
    intro j hj a e he
    have hne' : (u j a).coeff e ≠ 0 := Finsupp.mem_support_iff.1 he
    constructor
    · by_contra hlt; exact hne' (hlo j a e (not_le.1 hlt))
    · by_contra hlt; exact hne' (hhi j a e (by push Not at hlt; push_cast at hlt ⊢; linarith))
  -- the row of least level
  obtain ⟨j₁, -, hj₁⟩ := Finset.exists_min_image Finset.univ d ⟨⟨0, hr0⟩, Finset.mem_univ _⟩
  have hd₁ : d j₁ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have : 0 < ∑ j, d j := Finset.sum_pos (fun j _ => lt_of_lt_of_le hpos (hj₁ j (Finset.mem_univ _)))
      ⟨j₁, Finset.mem_univ _⟩
    omega
  by_cases hA : ∃ j₂, j₂ ≠ j₁ ∧ d j₂ ≤ k
  · obtain ⟨j₂, hj₂, hdj₂⟩ := hA
    by_cases hn1 : NotGX QM Q (u j₁)
    · exact ⟨u j₁, humem j₁, hwin j₁ (by omega), hn1⟩
    by_cases hn2 : NotGX QM Q (u j₂)
    · exact ⟨u j₂, humem j₂, hwin j₂ hdj₂, hn2⟩
    exfalso
    simp only [NotGX, not_forall, not_exists, not_not] at hn1 hn2
    obtain ⟨g1, hg1⟩ := hn1
    obtain ⟨g2, hg2⟩ := hn2
    set c : Fin r → FTT := fun j => if j = j₁ then g2 else if j = j₂ then -g1 else 0 with hc
    have hc0 := rows_indep u I hI c (fun a => by
      have hj₂' : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.2 ⟨hj₂, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁), ← Finset.add_sum_erase _ _ hj₂']
      rw [Finset.sum_eq_zero (fun j hj => by
        have h1' := Finset.ne_of_mem_erase hj
        have h2' := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
        simp [hc, h1', h2'])]
      simp only [hc, if_pos rfl, if_neg hj₂, hg1 a, hg2 a, if_true]
      ring)
    have hg1z : g1 = 0 := by
      have := congrFun hc0 j₂
      simpa [hc, hj₂] using this
    exact hune j₁ fun a => by rw [hg1 a, hg1z, zero_mul]
  · push Not at hA
    -- `d j₁ < 0`
    have hd₁' : d j₁ < 0 := by
      obtain ⟨j₂, hj₂⟩ : ∃ j₂ : Fin r, j₂ ≠ j₁ := by
        by_cases h0 : j₁ = ⟨0, hr0⟩
        · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
        · exact ⟨⟨0, hr0⟩, fun h => h0 h.symm⟩
      have hsplit := Finset.add_sum_erase Finset.univ d (Finset.mem_univ j₁)
      have hpos : 0 < ∑ j ∈ Finset.univ.erase j₁, d j :=
        Finset.sum_pos (fun j hj => by
          have := hA j (Finset.ne_of_mem_erase hj); omega) ⟨j₂, Finset.mem_erase.2 ⟨hj₂, Finset.mem_univ _⟩⟩
      omega
    refine ⟨u j₁, humem j₁, hwin j₁ (by omega), ?_⟩
    intro h
    by_contra hall
    push Not at hall
    -- first `xTight`: `h` constant
    have hlo1 : ∀ a, QBun.Lo (QBun.Bz QM Q a) (u j₁ a) := fun a e he => by
      by_contra hlt; exact (Finsupp.mem_support_iff.1 he) (hlo j₁ a e (not_le.1 hlt))
    have hhi1 : ∀ a, QBun.Hi (QBun.Ez QM Q a + (0 : ℕ)) (u j₁ a) := fun a e he => by
      by_contra hlt; push Not at hlt; push_cast at hlt
      unfold QBun.Ez at hlt
      exact (Finsupp.mem_support_iff.1 he) (hhi j₁ a e (by show d j₁ + E a < e; simp only [hE]; omega))
    obtain ⟨q0, hq0, hh0⟩ := xTight QM Q hG h 0 (u j₁) hall hlo1 hhi1
    -- second `xTight`: `h T^{-d}` constant
    set y' : Idx m₁ m₂ m₃ → Lp := fun a => LaurentPolynomial.T (-d j₁) * u j₁ a with hy'
    have hall' : ∀ a, algebraMap Lp FTT (y' a) =
        (algebraMap Lp FTT (LaurentPolynomial.T (-d j₁)) * h) * algebraMap Lp FTT (QC2.gvec QM Q QC2.pvec a) := by
      intro a; rw [hy', map_mul, hall a]; ring
    have hlo2 : ∀ a, QBun.Lo (QBun.Bz QM Q a) (y' a) := fun a e he => by
      have he' := Finsupp.mem_support_iff.1 he
      rw [hy', QSect.coeff_T_mul] at he'
      by_contra hlt
      exact he' (hlo j₁ a _ (by show e - -d j₁ < B a; simp only [hB]; push Not at hlt; unfold QBun.Bz at hlt; omega))
    have hhi2 : ∀ a, QBun.Hi (QBun.Ez QM Q a + (0 : ℕ)) (y' a) := fun a e he => by
      have he' := Finsupp.mem_support_iff.1 he
      rw [hy', QSect.coeff_T_mul] at he'
      by_contra hlt; push Not at hlt; push_cast at hlt
      exact he' (hhi j₁ a _ (by show d j₁ + E a < e - -d j₁; simp only [hE]; unfold QBun.Ez at hlt; omega))
    obtain ⟨q1, hq1, hh1⟩ := xTight QM Q hG _ 0 y' hall' hlo2 hhi2
    rw [toLaurent_eq_C_of_deg0 q0 hq0] at hh0
    rw [toLaurent_eq_C_of_deg0 q1 hq1, ← hh0, ← map_mul] at hh1
    have hL := IsFractionRing.injective Lp FTT hh1
    have hcoef := congrArg (fun f : Lp => f.coeff (-d j₁)) hL
    simp only [QSect.coeff_T_mul, sub_self] at hcoef
    have hd0 : -d j₁ ≠ 0 := by omega
    have hc0 : q0.coeff 0 = 0 := by
      simp only [LaurentPolynomial.C_apply, if_neg hd0, if_pos rfl] at hcoef
      exact hcoef.symm
    apply hune j₁
    intro a
    rw [hall a, ← hh0, hc0, map_zero, map_zero, zero_mul]

end CirclePlan.Assemble.QNG
