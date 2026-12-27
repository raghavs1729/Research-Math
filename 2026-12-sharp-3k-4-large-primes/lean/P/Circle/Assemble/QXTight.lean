import P.QD.QSectGrid
import P.QC.QSRho
import P.QC.QBStep
import P.QC.QSHyp

/-!
# Circle/Assemble/QXTight — `x(T)` is tight in the windows

`xTight`: if `h ∈ FT` and every `h · x(T)_a` (`x(T) = gvec P`, `x(T)_a = Σ_{a'} P_{a'} G(a', a)`) is a Laurent
polynomial with exponents in `[B_a, E_a + m]`, then `h` is a polynomial in `T` of degree `≤ m`.
Route (argument): (N) `G(ζ^r) ≠ 0` for `r < Q/4` (from `QSums.gam_inj`: the kernel of the three
forms `τ(·, l)` on `ℂ^D`, `|D| ≥ 9`, is nonzero); the list sums of `y = h x` vanish on `𝒮` (those of `x` do,
`QSums.rows_vanish`, and `evS(x_{a_r}) ≠ 0`); `QBun.full_lattice` gives `y = n G`, `n` Laurent; `n = h P` (`G`
invertible, `QBun.full_frames`), so `h = n_b / P_b` is Laurent; `QSect.poly_of_frames` gives the degree.
-/

open MvPolynomial Circle Circle.QC

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

namespace CirclePlan.Assemble.QNG

variable {m₁ m₂ m₃ : ℕ}

local notation "Lp" => LaurentPolynomial (Fp m₁ m₂ m₃)
local notation "Fq" => Fp m₁ m₂ m₃
local notation "FTT" => FT m₁ m₂ m₃

section Tight

variable (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

theorem card_idx_ge' (QM : QuarterModel m₁ m₂ m₃) : 4 ≤ Fintype.card (Idx m₁ m₂ m₃) := by
  have := QM.counts
  simp only [Idx, Fintype.card_sum, Fintype.card_fin]
  omega

/-- (N) at the matrix level: `G(ζ^r) ≠ 0` -/
theorem exists_gam_ne (hG : ∀ l, ListGrid QM Q l) {r : ℕ} (hr : r < Q / 4) :
    ∃ a' a : Idx m₁ m₂ m₃, QM.T.gAt Q (fun _ => true) r a' a ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  let φ : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun n l => ∑ a', n a' * QSums.tau QM Q r a' l
      map_add' := fun n n' => by funext l; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c n => by
        funext l
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
  have hlt : Module.finrank ℂ (Fin 3 → ℂ) < Module.finrank ℂ (Idx m₁ m₂ m₃ → ℂ) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have := card_idx_ge' QM; omega
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hlt)
  apply hn0
  refine QSums.gam_inj QM Q r hG hr n (fun a => ?_) (fun l => ?_)
  · exact Finset.sum_eq_zero fun a' _ => by rw [show QSums.Gam QM Q r a' a = 0 from hall a' a, mul_zero]
  · have h' : φ n = 0 := hn
    exact congrFun h' l

/-- (N): some coordinate of `x(T)` does not vanish at `ζ^r` -/
theorem exists_evS_x_ne (hG : ∀ l, ListGrid QM Q l) {r : ℕ} (hr : r < Q / 4) :
    ∃ a : Idx m₁ m₂ m₃, QC2.evS Q r (QC2.gvec QM Q QC2.pvec a) ≠ 0 := by
  classical
  obtain ⟨a', a, h⟩ := exists_gam_ne QM Q hG hr
  refine ⟨a, ?_⟩
  rw [QC2.evS_gvec]
  intro h0
  set c : Idx m₁ m₂ m₃ → ℂ := fun b => QM.T.gAt Q (fun _ => true) r b a
  have e : ∑ b, QC2.pvec b * algebraMap ℂ Fq (c b) =
      algebraMap (MvPolynomial (Idx m₁ m₂ m₃) ℂ) Fq (∑ b, _root_.MvPolynomial.X b * _root_.MvPolynomial.C (c b)) := by
    simp only [map_sum, map_mul, QC2.pvec]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← _root_.MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  have h1 : (∑ b, _root_.MvPolynomial.X b * _root_.MvPolynomial.C (c b) : MvPolynomial (Idx m₁ m₂ m₃) ℂ) = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Idx m₁ m₂ m₃) ℂ) Fq
    rw [map_zero, ← e]; exact h0
  have h2 := congrArg (_root_.MvPolynomial.eval (Pi.single a' (1 : ℂ))) h1
  simp only [map_sum, map_mul, _root_.MvPolynomial.eval_X, _root_.MvPolynomial.eval_C, map_zero] at h2
  rw [Finset.sum_eq_single a'] at h2
  · simp only [Pi.single_eq_same, one_mul] at h2; exact h h2
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

/-- the list sums of `y = h x` vanish on `𝒮` -/
theorem sums_vanish_hx (hG : ∀ l, ListGrid QM Q l) (h : FTT) (y : Idx m₁ m₂ m₃ → Lp)
    (hy : ∀ a, algebraMap Lp FTT (y a) = h * algebraMap Lp FTT (QC2.gvec QM Q QC2.pvec a)) :
    ∀ l : Fin 3, ∀ s, s < Q / 4 →
      QC2.evS Q s (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), y a) = 0 := by
  classical
  intro l s hs
  obtain ⟨a₀, ha₀⟩ := exists_evS_x_ne QM Q hG hs
  set F := Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l) with hF
  have hSx : QC2.evS Q s (∑ a ∈ F, QC2.gvec QM Q QC2.pvec a) = 0 := by
    have e : ∑ a ∈ F, QC2.gvec QM Q QC2.pvec a =
        ∑ a', LaurentPolynomial.C (QC2.pvec a') * ∑ a ∈ F, gLaurent QM.T Q a' a := by
      simp only [QC2.gvec, Finset.mul_sum]
      exact Finset.sum_comm
    rw [e, map_sum]
    refine Finset.sum_eq_zero fun a' _ => ?_
    rw [map_mul, QSums.rows_vanish QM Q hG hs a' l, mul_zero]
  have key : (∑ a ∈ F, y a) * QC2.gvec QM Q QC2.pvec a₀ =
      (∑ a ∈ F, QC2.gvec QM Q QC2.pvec a) * y a₀ := by
    apply IsFractionRing.injective Lp FTT
    simp only [map_mul, map_sum, hy]
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have := congrArg (QC2.evS Q s) key
  rw [map_mul, map_mul, hSx, zero_mul] at this
  exact (mul_eq_zero.1 this).resolve_right ha₀

/-- **`x(T)` is tight**: `h x` Laurent in the windows `[B_a, E_a + m]` forces `h` polynomial of degree `≤ m` -/
theorem xTight (hG : ∀ l, ListGrid QM Q l) (h : FTT) (m : ℕ) (y : Idx m₁ m₂ m₃ → Lp)
    (hy : ∀ a, algebraMap Lp FTT (y a) = h * algebraMap Lp FTT (QC2.gvec QM Q QC2.pvec a))
    (hlo : ∀ a, QBun.Lo (QBun.Bz QM Q a) (y a)) (hhi : ∀ a, QBun.Hi (QBun.Ez QM Q a + m) (y a)) :
    ∃ q : Polynomial Fq, q.natDegree ≤ m ∧ algebraMap Lp FTT (Polynomial.toLaurent q) = h := by
  classical
  obtain ⟨n, hn⟩ := QBun.full_lattice QM Q hG y (sums_vanish_hx QM Q hG h y hy)
  obtain ⟨A0, Ai, d0, di, f1, f2, f3, f4, g1, g2, g3, g4⟩ := QBun.full_frames QM Q hG
  set z : Idx m₁ m₂ m₃ → FTT := fun b =>
    algebraMap Lp FTT (n b) - h * algebraMap Lp FTT (LaurentPolynomial.C (QC2.pvec b)) with hz
  have hz0 : ∀ a, ∑ b, z b * algebraMap Lp FTT (QBun.Gm QM Q b a) = 0 := by
    intro a
    have e1 := congrArg (algebraMap Lp FTT) (hn a)
    rw [hy a] at e1
    simp only [map_sum, map_mul, QBun.Gm, Matrix.of_apply] at e1
    simp only [hz, sub_mul, Finset.sum_sub_distrib, QBun.Gm, Matrix.of_apply]
    rw [sub_eq_zero]
    rw [← e1, QC2.gvec, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_mul]; ring
  set M0 : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) Lp :=
    Matrix.of fun a b => LaurentPolynomial.T (-QBun.Bz QM Q a) * A0 a b with hM0
  have hd0 : algebraMap Lp FTT d0 ≠ 0 := fun h0 =>
    f3 (IsFractionRing.injective Lp FTT (h0.trans (map_zero _).symm))
  have hzc : ∀ c, z c = 0 := by
    intro c
    have e2 : ∑ a, (∑ b, z b * algebraMap Lp FTT (QBun.Gm QM Q b a)) * algebraMap Lp FTT (M0 a c) =
        z c * algebraMap Lp FTT d0 := by
      have e3 : ∀ b, ∑ a, algebraMap Lp FTT (QBun.Gm QM Q b a) * algebraMap Lp FTT (M0 a c) =
          algebraMap Lp FTT ((d0 • (1 : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) Lp)) b c) := by
        intro b
        rw [← f1, Matrix.mul_apply, map_sum]
        exact Finset.sum_congr rfl fun a _ => (map_mul _ _ _).symm
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc, ← Finset.mul_sum, e3]
      rw [Finset.sum_eq_single c]
      · simp
      · intro b _ hb; simp [Matrix.one_apply, hb]
      · simp
    have e4 : ∑ a, (∑ b, z b * algebraMap Lp FTT (QBun.Gm QM Q b a)) * algebraMap Lp FTT (M0 a c) = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [hz0 a, zero_mul]
    rw [e4] at e2
    exact (mul_eq_zero.1 e2.symm).resolve_right hd0
  have hm1 := QM.counts.1
  set b : Idx m₁ m₂ m₃ := Sum.inl ⟨0, by omega⟩
  obtain ⟨q, hq, hdeg⟩ := QSect.poly_of_frames (QBun.Gm QM Q) A0 Ai (QBun.Bz QM Q) (QBun.Ez QM Q) d0 di f1 f2 f3 f4
    g1 g2 g3 g4 m n y hn hlo hhi b
  have hp : QC2.pvec (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) b ≠ 0 := by
    intro h0
    have := IsFractionRing.injective (_root_.MvPolynomial (Idx m₁ m₂ m₃) ℂ) Fq (h0.trans (map_zero _).symm)
    exact _root_.MvPolynomial.X_ne_zero b this
  refine ⟨Polynomial.C (QC2.pvec b)⁻¹ * q, (Polynomial.natDegree_C_mul_le _ _).trans hdeg, ?_⟩
  have hzb := hzc b
  rw [hz, sub_eq_zero, ← hq] at hzb
  have hCp : algebraMap Lp FTT (LaurentPolynomial.C (QC2.pvec b)⁻¹) *
      algebraMap Lp FTT (LaurentPolynomial.C (QC2.pvec b)) = 1 := by
    rw [← map_mul, ← map_mul, inv_mul_cancel₀ hp, map_one, map_one]
  rw [map_mul, Polynomial.toLaurent_C, map_mul, hzb, mul_comm h, ← mul_assoc, hCp, one_mul]

end Tight

end CirclePlan.Assemble.QNG
