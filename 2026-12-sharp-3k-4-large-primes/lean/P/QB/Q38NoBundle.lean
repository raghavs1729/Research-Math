import P.QB.BundleGlue
import P.QB.Q36Phases2

/-!
# QB/Q38NoBundle — `Q38Section` from `Q38Det` alone

The library fact is now proved for non-empty windows (`Bundle.bundleSectionsNE`, elementary), and the full
digits are non-empty for large `Q`. So `Q38Section` follows from the quarter input `Q38Det`
(`q38Section_of_det`; same proof as `q38Section_of`).
-/

open MvPolynomial Matrix Module

noncomputable section

namespace Circle.QB

theorem q38Section_of_det (hD : Q38Det) : Q38Section := by
  intro hQU m₁ m₂ m₃ QM S3 l hW
  obtain ⟨q₀, Q₀, hq₀, h⟩ := hD hQU QM S3 l hW
  set Q₄ := ∑ v : Idx m₁ m₂ m₃, ⌈1 / (QM.T.endOf v - QM.T.startOf v)⌉₊
  refine ⟨q₀, Q₀ + Q₄, hq₀, fun Q hQ hQ0 x tm hmd => ?_⟩
  obtain ⟨p, ord, Sig, h2, hA, hK, hS, hne, hP⟩ := h Q hQ (by omega) x tm hmd
  set lo : Idx m₁ m₂ m₃ → ℤ := fun i => ⌈(Q : ℝ) * QM.T.startOf i⌉
  set hi : Idx m₁ m₂ m₃ → ℤ := fun i => ⌊(Q : ℝ) * QM.T.endOf i⌋
  have hlh : ∀ i, lo i ≤ hi i := by
    intro a
    have h3 : ⌈1 / (QM.T.endOf a - QM.T.startOf a)⌉₊ ≤ Q₄ :=
      Finset.single_le_sum (f := fun v => ⌈1 / (QM.T.endOf v - QM.T.startOf v)⌉₊)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    have h4 : (⌈1 / (QM.T.endOf a - QM.T.startOf a)⌉₊ : ℝ) ≤ Q := by exact_mod_cast (by omega : _ ≤ Q)
    have h5 := le_trans (Nat.le_ceil (1 / (QM.T.endOf a - QM.T.startOf a))) h4
    rw [div_le_iff₀ (arc_len_pos QM.T a)] at h5
    have hdig := exists_digit QM.T a (Q := Q) (by linarith)
    rw [fullDigits, Finset.mem_Icc] at hdig
    exact hdig.2
  have hdim := Bundle.bundleSectionsNE (omegaT QM.T Q x) lo hi hlh p ord Sig hA hK hS hne hP
  -- arrays versus window tuples
  have heval : ∀ (z : Idx m₁ m₂ m₃ → ℤ → ℂ) (t : ℂ),
      winEval (lo := lo) (hi := hi) (fun q => z q.1.1 q.1.2) t = evalArr QM.T Q z t := by
    intro z t; funext i
    simp only [winEval, evalArr, fullDigits]
    exact Finset.sum_attach (Finset.Icc (lo i) (hi i)) (fun u => z i u * t ^ u)
  set rx : winIdx lo hi → ℂ := fun q => x q.1.1 q.1.2
  have hrx : rx ∈ winKer (omegaT QM.T Q x) lo hi := fun t _ => by
    rw [heval, omegaT, omegaAt, Trio.tauZ, contract_mulVec_self]
  -- a kernel tuple off the line `ℂ rx`
  obtain ⟨y, hy, hny⟩ : ∃ y ∈ winKer (omegaT QM.T Q x) lo hi, ∀ c : ℂ, y ≠ c • rx := by
    by_contra hcon
    push Not at hcon
    have hle : winKer (omegaT QM.T Q x) lo hi ≤ Submodule.span ℂ {rx} := fun y hy => by
      obtain ⟨c, hc⟩ := hcon y hy
      rw [hc]; exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
    have h1 := Submodule.finrank_mono hle
    have h3 : finrank ℂ (Submodule.span ℂ ({rx} : Set (winIdx lo hi → ℂ))) ≤ 1 := by
      simpa using finrank_span_le_card ({rx} : Set (winIdx lo hi → ℂ))
    omega
  set yarr : Idx m₁ m₂ m₃ → ℤ → ℂ := fun v u =>
    if hu : u ∈ fullDigits QM.T Q v then y ⟨⟨v, u⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ v, hu⟩⟩ else 0
  have hyy : (fun q : winIdx lo hi => yarr q.1.1 q.1.2) = y := by
    funext q
    have hq : q.1.2 ∈ fullDigits QM.T Q q.1.1 := (Finset.mem_sigma.1 q.2).2
    simp only [yarr, dif_pos hq]
  refine ⟨yarr, fun t ht => ?_, fun ⟨c, hc⟩ => hny c ?_⟩
  · have := hy t ht
    rw [← hyy, heval] at this
    exact this
  · rw [← hyy]
    funext q
    have hq : q.1.2 ∈ fullDigits QM.T Q q.1.1 := (Finset.mem_sigma.1 q.2).2
    simp only [Pi.smul_apply, smul_eq_mul, rx]
    exact hc q.1.1 q.1.2 hq

end Circle.QB
