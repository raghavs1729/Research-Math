import P.QC.QC2Resp
import P.QC.LWin
import P.QC.QBAsm

/-!
# QC/QBStep — the bundle step of `lem:w3-response` from `deg 𝒰_Q ≥ 0` and the vanishing of the sums on `𝒮`

Source: `w3-orbit.tex`, proof of `lem:w3-response`, first paragraph (l.270–277).

`QBun.bundleStep_of_deg`: for a quarter model on an admissible grid, a subspace `𝒰` with
* `DegNonneg QM.T Q {polynomial fields of 𝒰}` (`lem:w3-degU`, Plücker encoding), and
* (R1) every Laurent vector of the substituted `𝒰` has list sums vanishing at the points `ζ^s`, `s < Q/4`, of `𝒮`
  (piece (1): the regular sections of `𝒰_Q` at `ξ ∈ 𝒮` form `𝒰_𝒪`, whose sums are divisible by `s`),
the substituted `𝒰` is spanned by vectors `G(T)ᵗC` with `C` constant: `substSpan ≤ constSpan`.

Pieces proved here: (2) regularity of `G^{-t}𝒰_Q` on `𝔾_m` from (R1) (`full_lattice`, from `LGrid.lattice`) and the
frames at `0`, `∞` (`full_frames`); (4) the degree argument (`plucker_const`, `const_span`), without a splitting
theorem.
-/

open MvPolynomial Circle Circle.QC Matrix

noncomputable section

set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace QBun

variable {m₁ m₂ m₃ : ℕ}

local notation "Lp" => LaurentPolynomial (Fp m₁ m₂ m₃)
local notation "Kz" => Kzx m₁ m₂ m₃
local notation "SZ" => MvPolynomial (ZX m₁ m₂ m₃) ℂ
local notation "FTT" => FT m₁ m₂ m₃
local notation "Fq" => Fp m₁ m₂ m₃

theorem Lo_of_lo {K : Type*} [Field K] (f : LaurentPolynomial K) : Lo (lo f) f := by
  intro k hk
  have hs : f.coeff.support.Nonempty := ⟨k, hk⟩
  simp only [lo, dif_pos hs]
  exact Finset.min'_le _ _ hk

theorem Hi_of_hi {K : Type*} [Field K] (f : LaurentPolynomial K) : Hi (hi f) f := by
  intro k hk
  have hs : f.coeff.support.Nonempty := ⟨k, hk⟩
  simp only [hi, dif_pos hs]
  exact Finset.le_max' _ _ hk

theorem icc_inj {a b c d : ℤ} (h : Finset.Icc c d = Finset.Icc a b) (hab : a ≤ b) : c = a ∧ d = b := by
  have ha : a ∈ Finset.Icc c d := by rw [h]; exact Finset.mem_Icc.2 ⟨le_rfl, hab⟩
  have hb : b ∈ Finset.Icc c d := by rw [h]; exact Finset.mem_Icc.2 ⟨hab, le_rfl⟩
  rw [Finset.mem_Icc] at ha hb
  have hc : c ∈ Finset.Icc a b := by rw [← h]; exact Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
  have hd : d ∈ Finset.Icc a b := by rw [← h]; exact Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
  rw [Finset.mem_Icc] at hc hd
  omega

section Grid

variable (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

/-- the grid matrix `G(T)` -/
def Gm : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) Lp := Matrix.of fun a' a => gLaurent QM.T Q a' a

/-- `B_a`, `E_a` -/
def Bz (a : Idx m₁ m₂ m₃) : ℤ := ⌈(Q : ℝ) * QM.T.startOf a⌉
def Ez (a : Idx m₁ m₂ m₃) : ℤ := ⌊(Q : ℝ) * QM.T.endOf a⌋

/-- the point `ζ^s` -/
def ptS (s : ℕ) : Fqˣ := Units.mk0 _ (QC2.zeta_s_ne (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s)

open Classical in
/-- `𝒮` -/
def setS : Finset Fqˣ := (Finset.range (Q / 4)).image (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q)

theorem evL_ptS (s : ℕ) (f : Lp) : evL (ptS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q s) f = QC2.evS Q s f := rfl

theorem Gm_off {a' a : Idx m₁ m₂ m₃} (h : listOf a' ≠ listOf a) : Gm QM Q a' a = 0 := by
  simp [Gm, gLaurent, h]

theorem card_setS : (setS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q).card = Q / 4 := by
  classical
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  rw [setS, Finset.card_image_of_injOn, Finset.card_range]
  intro s hs s' hs' h
  have h1 := congrArg (fun ξ : Fqˣ => (ξ : Fq)) h
  simp only [ptS, Units.val_mk0] at h1
  have h2 := (algebraMap ℂ Fq).injective h1
  simp only [zpow_natCast] at h2
  simp only [Finset.coe_range, Set.mem_Iio] at hs hs'
  exact (isPrimitiveRoot_zeta Q).pow_inj (by omega) (by omega) h2

theorem lgrid (l : Fin 3) (hG : ListGrid QM Q l) :
    LGrid (Matrix.of fun a' a : ListIdx m₁ m₂ m₃ l => gLaurent QM.T Q a'.1 a.1)
      (fun a => Bz QM Q a.1) (fun a => Ez QM Q a.1) (setS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q) := by
  classical
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  obtain ⟨m, e, B, E, hBE, hord, hwrap, hdig, hU, hj, hR⟩ := hG
  have hBEz : ∀ a : ListIdx m₁ m₂ m₃ l, Bz QM Q a.1 = B a ∧ Ez QM Q a.1 = E a := by
    intro a
    have := hdig a
    simp only [Trio.digitsOfArc, if_true] at this
    exact icc_inj this (hBE a)
  have hsum : ∀ (s : ℕ) (a' : ListIdx m₁ m₂ m₃ l),
      ∑ a : ListIdx m₁ m₂ m₃ l, QM.T.gAt Q (fun _ => true) s a'.1 a.1 =
        (QC.gMat (q := zeta Q) e B E (zeta Q ^ (s : ℤ)) *ᵥ fun _ => 1) a' := by
    intro s a'
    rw [← gAt_eq_gMat QM Q l e B E hdig hU hj s]
    simp [Matrix.mulVec, dotProduct]
  refine ⟨fun a' a k hk => (LWin_gLaurent QM.T Q a'.1 a.1 k hk).1,
    fun a' a k hk => (LWin_gLaurent QM.T Q a'.1 a.1 k hk).2, ?_, ?_, ?_⟩
  · rw [card_setS]
    have : ∀ a : ListIdx m₁ m₂ m₃ l, Ez QM Q a.1 - Bz QM Q a.1 = ((E a - B a).toNat : ℤ) := by
      intro a; rw [(hBEz a).1, (hBEz a).2, Int.toNat_of_nonneg (by have := hBE a; omega)]
    rw [Finset.sum_congr rfl fun a _ => this a, ← Nat.cast_sum, hR]
  · intro ξ hξ a'
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hξ
    rw [Finset.mem_range] at hs
    rw [evL_ptS, map_sum]
    simp only [Matrix.of_apply, QC2.evS_gLaurent]
    rw [← map_sum, hsum s a', gMat_mulVec_one e (isPrimitiveRoot_zeta Q) hQ B E hBE hord hwrap (by rw [hR]; exact hs)]
    simp
  · intro h0
    have h1 := congrArg (QC2.evS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q (Q / 4)) h0
    rw [RingHom.map_det, map_zero] at h1
    have e2 : (QC2.evS (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) Q (Q / 4)).mapMatrix
        (Matrix.of fun a' a : ListIdx m₁ m₂ m₃ l => gLaurent QM.T Q a'.1 a.1) =
        (algebraMap ℂ Fq).mapMatrix
          (Matrix.of fun a' a : ListIdx m₁ m₂ m₃ l => QM.T.gAt Q (fun _ => true) (Q / 4) a'.1 a.1) := by
      ext a' a
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, QC2.evS_gLaurent]
    rw [e2, ← RingHom.map_det] at h1
    have h3 := (algebraMap ℂ Fq).injective (h1.trans (map_zero _).symm)
    rw [gAt_eq_gMat QM Q l e B E hdig hU hj,
      det_G_eq_zero_iff e (isPrimitiveRoot_zeta Q) hQ B E hBE hord hwrap (Nat.div_lt_self hQ (by norm_num)), hR] at h3
    exact lt_irrefl _ h3

theorem lo_prod3 (d : Fin 3 → Lp) (hd : ∀ l, d l ≠ 0) (h0 : ∀ l, lo (d l) = 0) : lo (∏ l, d l) = 0 := by
  rw [Fin.prod_univ_three, lo_mul (mul_ne_zero (hd 0) (hd 1)) (hd 2), lo_mul (hd 0) (hd 1), h0, h0, h0]; rfl

theorem hi_prod3 (d : Fin 3 → Lp) (hd : ∀ l, d l ≠ 0) (h0 : ∀ l, hi (d l) = 0) : hi (∏ l, d l) = 0 := by
  rw [Fin.prod_univ_three, hi_mul (mul_ne_zero (hd 0) (hd 1)) (hd 2), hi_mul (hd 0) (hd 1), h0, h0, h0]; rfl

/-- **the frames of `G` at `0` and `∞`** (`lem:w3-grid`(a)) -/
theorem full_frames (hG : ∀ l, ListGrid QM Q l) :
    ∃ (A0 Ai : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) Lp) (d0 di : Lp),
      Gm QM Q * (Matrix.of fun a b => LaurentPolynomial.T (-Bz QM Q a) * A0 a b) = d0 • (1 : Matrix _ _ Lp) ∧
      (∀ a b, Lo 0 (A0 a b)) ∧ d0 ≠ 0 ∧ lo d0 = 0 ∧
      Gm QM Q * (Matrix.of fun a b => LaurentPolynomial.T (-Ez QM Q a) * Ai a b) = di • (1 : Matrix _ _ Lp) ∧
      (∀ a b, Hi 0 (Ai a b)) ∧ di ≠ 0 ∧ hi di = 0 := by
  choose A0 d0 h01 h02 h03 h04 using fun l => (lgrid QM Q l (hG l)).frame0
  choose Ai di hi1 hi2 hi3 hi4 using fun l => (lgrid QM Q l (hG l)).frameInf
  have hoff : ∀ a' a : Idx m₁ m₂ m₃, listOf a' ≠ listOf a → Gm QM Q a' a = 0 := fun a' a h => Gm_off QM Q h
  refine ⟨_, _, _, _, block_frame listOf (Gm QM Q) hoff (fun a => LaurentPolynomial.T (-Bz QM Q a)) A0 d0 h01,
    ?_, Finset.prod_ne_zero_iff.2 fun l _ => h03 l, lo_prod3 d0 h03 h04,
    block_frame listOf (Gm QM Q) hoff (fun a => LaurentPolynomial.T (-Ez QM Q a)) Ai di hi1,
    ?_, Finset.prod_ne_zero_iff.2 fun l _ => hi3 l, hi_prod3 di hi3 hi4⟩
  · intro a b
    split_ifs with h
    · have := (h02 (listOf b) ⟨a, h⟩ ⟨b, rfl⟩).mul
        (Lo.prod (Finset.univ.erase (listOf b)) d0 fun l _ => by
          have := Lo_of_lo (d0 l); rwa [h04 l] at this)
      simpa using this
    · exact Lo.zero 0
  · intro a b
    split_ifs with h
    · have := (hi2 (listOf b) ⟨a, h⟩ ⟨b, rfl⟩).mul
        (Hi.prod (Finset.univ.erase (listOf b)) di fun l _ => by
          have := Hi_of_hi (di l); rwa [hi4 l] at this)
      simpa using this
    · exact Hi.zero 0

/-- **regularity on `𝔾_m`**: a Laurent vector whose list sums vanish on `𝒮` is `n·G` with `n` Laurent -/
theorem full_lattice (hG : ∀ l, ListGrid QM Q l) (y : Idx m₁ m₂ m₃ → Lp)
    (hy : ∀ l : Fin 3, ∀ s, s < Q / 4 →
      QC2.evS Q s (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), y a) = 0) :
    ∃ n : Idx m₁ m₂ m₃ → Lp, ∀ a, y a = ∑ a', n a' * Gm QM Q a' a := by
  classical
  refine block_lattice listOf (Gm QM Q) (fun a' a h => Gm_off QM Q h) y fun l => ?_
  refine (lgrid QM Q l (hG l)).lattice (fun a => y a.1) fun ξ hξ => ?_
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hξ
  rw [evL_ptS, ← Finset.sum_subtype (Finset.univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = l) (by simp) y]
  exact hy l s (Finset.mem_range.1 hs)

end Grid

/-! ## minors and Plücker coordinates -/

section Minor

variable {r : ℕ} (w : Fin r → Idx m₁ m₂ m₃ → LaurentPolynomial (Fp m₁ m₂ m₃))

/-- the minor of the columns of `I` in their standard order (`plucker`) -/
def minorI (I : {I : Finset (Idx m₁ m₂ m₃) // I.card = r}) : Lp :=
  ((Matrix.of w).submatrix id fun k : Fin r => (I.1.equivFin.symm (k.cast I.2.symm) : Idx m₁ m₂ m₃)).det

theorem minor_plucker (g : Fin r → Idx m₁ m₂ m₃) :
    ((Matrix.of w).submatrix id g).det = 0 ∨
    ∃ I : {I : Finset (Idx m₁ m₂ m₃) // I.card = r},
      (∀ c : Idx m₁ m₂ m₃ → ℤ, ∑ k, c (g k) = ∑ v ∈ I.1, c v) ∧
      (((Matrix.of w).submatrix id g).det = minorI w I ∨ ((Matrix.of w).submatrix id g).det = -minorI w I) := by
  classical
  by_cases hg : Function.Injective g
  · right
    have hcard : (Finset.univ.image g).card = r := by
      rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
    set I : {I : Finset (Idx m₁ m₂ m₃) // I.card = r} := ⟨Finset.univ.image g, hcard⟩ with hI
    refine ⟨I, fun c => (Finset.sum_image fun x _ y _ h => hg h).symm, ?_⟩
    set eI : Fin r → Idx m₁ m₂ m₃ := fun k => (I.1.equivFin.symm (k.cast I.2.symm) : Idx m₁ m₂ m₃) with heI
    have hmem : ∀ k, g k ∈ I.1 := fun k => Finset.mem_image_of_mem g (Finset.mem_univ k)
    set π : Fin r → Fin r := fun k => (I.1.equivFin ⟨g k, hmem k⟩).cast I.2 with hπ
    have hπg : ∀ k, eI (π k) = g k := by
      intro k
      simp only [heI, hπ]
      have : ((I.1.equivFin ⟨g k, hmem k⟩).cast I.2).cast I.2.symm = I.1.equivFin ⟨g k, hmem k⟩ := by
        ext; rfl
      rw [this, Equiv.symm_apply_apply]
    have hπinj : Function.Injective π := by
      intro k k' h
      apply hg
      rw [← hπg k, ← hπg k', h]
    set σ : Equiv.Perm (Fin r) := Equiv.ofBijective π (Finite.injective_iff_bijective.1 hπinj) with hσ
    have e1 : (Matrix.of w).submatrix id g = ((Matrix.of w).submatrix id eI).submatrix id σ := by
      ext j k
      simp only [Matrix.submatrix_apply, id_eq, hσ, Equiv.ofBijective_apply, hπg]
    have e2 : minorI w I = ((Matrix.of w).submatrix id eI).det := rfl
    rw [e1, Matrix.det_permute', e2]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · left; rw [h]; simp
    · right; rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]; ring
  · left
    rw [Function.Injective] at hg
    push_neg at hg
    obtain ⟨k, k', hkk, hne⟩ := hg
    exact Matrix.det_zero_of_column_eq hne fun i => by simp [hkk]

end Minor

/-! ## the bundle step -/

section Step

variable (QM : QuarterModel m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hG : ∀ l, ListGrid QM Q l)

/-- the substituted `𝒰` is the span of its substituted polynomial fields -/
theorem substSpan_eq (𝒰 : Submodule Kz (Idx m₁ m₂ m₃ → Kz)) :
    QC2.substSpan (QC2.psiK QM Q hG) 𝒰 =
      Submodule.span FTT ((fun (Y : Idx m₁ m₂ m₃ → SZ) a => algebraMap Lp FTT (substLaurent QM.T Q (Y a))) ''
        {Y | (fun a => algebraMap SZ Kz (Y a)) ∈ 𝒰}) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨U, hU, rfl⟩
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors SZ) (fun a : Idx m₁ m₂ m₃ => U a)
    choose Y hY using hb
    have hb0 : algebraMap SZ Kz (b : SZ) ≠ 0 := by
      have := nonZeroDivisors.ne_zero b.2
      exact fun h => this ((IsFractionRing.injective SZ Kz) (h.trans (map_zero _).symm))
    have hYU : (fun a => algebraMap SZ Kz (Y a)) = algebraMap SZ Kz (b : SZ) • U := by
      funext a; rw [hY a]; simp [Algebra.smul_def]
    have hψ : QC2.psiK QM Q hG (algebraMap SZ Kz (b : SZ)) ≠ 0 :=
      fun h => hb0 ((QC2.psiK_injective QM Q hG) (h.trans (map_zero _).symm))
    have e : QC2.vmap (QC2.psiK QM Q hG) U = (QC2.psiK QM Q hG (algebraMap SZ Kz (b : SZ)))⁻¹ •
        (fun a => algebraMap Lp FTT (substLaurent QM.T Q (Y a))) := by
      funext a
      have h1 : algebraMap Lp FTT (substLaurent QM.T Q (Y a)) =
          QC2.psiK QM Q hG (algebraMap SZ Kz (b : SZ)) * QC2.psiK QM Q hG (U a) := by
        rw [← map_mul, ← QC.sigmaH_apply, ← QC2.psiK_alg QM Q hG (Y a)]
        congr 1
        exact congrFun hYU a
      simp only [QC2.vmap, Pi.smul_apply, smul_eq_mul, h1]
      field_simp
    rw [e]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Y, ?_, rfl⟩)
    show (fun a => algebraMap SZ Kz (Y a)) ∈ 𝒰
    rw [hYU]; exact 𝒰.smul_mem _ hU
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨Y, hY, rfl⟩
    refine Submodule.subset_span ⟨fun a => algebraMap SZ Kz (Y a), hY, ?_⟩
    funext a
    simp only [QC2.vmap]
    rw [QC2.psiK_alg QM Q hG (Y a), QC.sigmaH_apply]

/-- **the bundle step** from `deg 𝒰_Q ≥ 0` and the vanishing of the sums on `𝒮` -/
theorem bundleStep_of_deg (𝒰 : Submodule Kz (Idx m₁ m₂ m₃ → Kz))
    (hdeg : DegNonneg QM.T Q {Y | (fun a => algebraMap SZ Kz (Y a)) ∈ 𝒰})
    (hR1 : ∀ y : Idx m₁ m₂ m₃ → Lp, (fun a => algebraMap Lp FTT (y a)) ∈ QC2.substSpan (QC2.psiK QM Q hG) 𝒰 →
      ∀ l : Fin 3, ∀ s, s < Q / 4 →
        QC2.evS Q s (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), y a) = 0) :
    QC2.substSpan (QC2.psiK QM Q hG) 𝒰 ≤ QC2.constSpan QM Q hG 𝒰 := by
  classical
  obtain ⟨r, w, hspan, hind, -, hdegc⟩ := hdeg
  have hpl : ∀ I : {I : Finset (Idx m₁ m₂ m₃) // I.card = r}, plucker w I = minorI w I := fun _ => rfl
  simp only [hpl] at hdegc
  have hSpanW : Submodule.span FTT (Set.range fun (j : Fin r) (a : Idx m₁ m₂ m₃) => algebraMap Lp FTT (w j a)) =
      QC2.substSpan (QC2.psiK QM Q hG) 𝒰 := hspan.trans (substSpan_eq QM Q hG 𝒰).symm
  -- regularity: `W = N G`
  have hwmem : ∀ j, (fun a => algebraMap Lp FTT (w j a)) ∈ QC2.substSpan (QC2.psiK QM Q hG) 𝒰 := fun j => by
    rw [← hSpanW]; exact Submodule.subset_span ⟨j, rfl⟩
  choose n hn using fun j => full_lattice QM Q hG (w j) (hR1 (w j) (hwmem j))
  have hW : (Matrix.of w : Matrix (Fin r) (Idx m₁ m₂ m₃) Lp) = Matrix.of n * Gm QM Q := by
    refine Matrix.ext fun j a => ?_
    rw [Matrix.mul_apply]; exact hn j a
  obtain ⟨A0, Ai, d0, di, f1, f2, f3, f4, g1, g2, g3, g4⟩ := full_frames QM Q hG
  -- orders of the Plücker coordinates
  set P : Finset {I : Finset (Idx m₁ m₂ m₃) // I.card = r} := Finset.univ.filter fun I => minorI w I ≠ 0 with hP
  set av : {I : Finset (Idx m₁ m₂ m₃) // I.card = r} → ℤ :=
    fun I => ordZero (minorI w I) - ∑ v ∈ I.1, Bz QM Q v with hav
  set bv : {I : Finset (Idx m₁ m₂ m₃) // I.card = r} → ℤ :=
    fun I => degTop (minorI w I) - ∑ v ∈ I.1, Ez QM Q v with hbv
  obtain ⟨α, β, hαβ, hα, hβ⟩ : ∃ α β : ℤ, β ≤ α ∧ (∀ I ∈ P, α ≤ av I) ∧ ∀ I ∈ P, bv I ≤ β := by
    by_cases hPne : P.Nonempty
    · obtain ⟨I, hI, hmin⟩ := Finset.exists_min_image P av hPne
      obtain ⟨I', hI', hmax⟩ := Finset.exists_max_image P bv hPne
      refine ⟨av I, bv I', ?_, hmin, hmax⟩
      have := hdegc I I' (Finset.mem_filter.1 hI).2 (Finset.mem_filter.1 hI').2
      simp only [hav, hbv, Bz, Ez]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hPne
      exact ⟨0, 0, le_rfl, by simp [hPne], by simp [hPne]⟩
  have hLoW : ∀ g : Fin r → Idx m₁ m₂ m₃,
      Lo α (LaurentPolynomial.T (-∑ k, Bz QM Q (g k)) * ((Matrix.of w).submatrix id g).det) := by
    intro g
    rcases minor_plucker w g with h0 | ⟨I, hsum, hpm⟩
    · rw [h0, mul_zero]; exact Lo.zero α
    · by_cases hI : minorI w I = 0
      · rcases hpm with h | h <;> rw [h, hI] <;> simp [Lo.zero]
      · have hmem : I ∈ P := Finset.mem_filter.2 ⟨Finset.mem_univ _, hI⟩
        have h1 := hα I hmem
        have h2 : Lo (ordZero (minorI w I)) (minorI w I) := Lo_of_lo _
        have h3 : Lo (-∑ k, Bz QM Q (g k) + ordZero (minorI w I))
            (LaurentPolynomial.T (-∑ k, Bz QM Q (g k)) * minorI w I) := (Lo.T' le_rfl).mul h2
        have h4 : α ≤ -∑ k, Bz QM Q (g k) + ordZero (minorI w I) := by
          rw [hsum (Bz QM Q)]; simp only [hav] at h1; linarith
        rcases hpm with h | h
        · rw [h]; exact h3.mono h4
        · rw [h, show LaurentPolynomial.T (-∑ k, Bz QM Q (g k)) * -minorI w I =
            -(LaurentPolynomial.T (-∑ k, Bz QM Q (g k)) * minorI w I) by ring]
          exact (h3.mono h4).neg
  have hHiW : ∀ g : Fin r → Idx m₁ m₂ m₃,
      Hi β (LaurentPolynomial.T (-∑ k, Ez QM Q (g k)) * ((Matrix.of w).submatrix id g).det) := by
    intro g
    rcases minor_plucker w g with h0 | ⟨I, hsum, hpm⟩
    · rw [h0, mul_zero]; exact Hi.zero β
    · by_cases hI : minorI w I = 0
      · rcases hpm with h | h <;> rw [h, hI] <;> simp [Hi.zero]
      · have hmem : I ∈ P := Finset.mem_filter.2 ⟨Finset.mem_univ _, hI⟩
        have h1 := hβ I hmem
        have h2 : Hi (degTop (minorI w I)) (minorI w I) := Hi_of_hi _
        have h3 : Hi (-∑ k, Ez QM Q (g k) + degTop (minorI w I))
            (LaurentPolynomial.T (-∑ k, Ez QM Q (g k)) * minorI w I) := (Hi.T' le_rfl).mul h2
        have h4 : -∑ k, Ez QM Q (g k) + degTop (minorI w I) ≤ β := by
          rw [hsum (Ez QM Q)]; simp only [hbv] at h1; linarith
        rcases hpm with h | h
        · rw [h]; exact h3.mono h4
        · rw [h, show LaurentPolynomial.T (-∑ k, Ez QM Q (g k)) * -minorI w I =
            -(LaurentPolynomial.T (-∑ k, Ez QM Q (g k)) * minorI w I) by ring]
          exact (h3.mono h4).neg
  -- constant Plücker vector and Cramer
  choose c hc using plucker_const (Matrix.of n) (Matrix.of w) (Gm QM Q) A0 Ai (Bz QM Q) (Ez QM Q) d0 di α β hαβ hW
    f1 f2 f3 f4 g1 g2 g3 g4 hLoW hHiW
  obtain ⟨u, hu1, hu2⟩ := const_span (algebraMap Lp FTT) (IsFractionRing.injective Lp FTT) (Matrix.of n)
    (Matrix.of w) (Gm QM Q) hW α c hc hind
  rw [← hSpanW]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  refine (Submodule.span_le.2 ?_) (hu2 i)
  rintro _ ⟨j, rfl⟩
  refine Submodule.subset_span ⟨?_, u j, rfl⟩
  rw [← hSpanW]
  exact hu1 j

end Step

end QBun
