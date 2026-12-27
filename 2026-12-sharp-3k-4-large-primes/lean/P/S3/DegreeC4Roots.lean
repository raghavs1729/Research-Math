import P.S3.DegreeC4
import P.S45.AlgBranchSimple

/-!
# S3/DegreeC4Roots — `DgRoots`: the nonzero roots of `det G` (w2-a6, Lemma `w2-inputs`(a))

`DgRootsAt T Q L` (DegreeC4.lean): a root `u ≠ 0` of `det G` is `1` or `ζ^n` with `n ∈ 𝒮 ∪ band`.

Proof. `det Gᵀ(u) = 0` gives a kernel vector; its restriction to one list `l` is a kernel vector of the block
`P0_l(u)` (block A, `AlgBranchSimple.lean`), so `u` is a root of `det P0_l`, a nonzero polynomial of degree `≤ R_l`
with the `R_l` distinct roots `ζ^s`, `s < R_l`; hence `u = ζ^s`, `s < R_l`. By `QInt` and balance
`R_l = #digits(l) − m_l ≤ aQ`, so `s = 0` or `1 ≤ s ≤ ⌊aQ⌋ − 1`.

Proved here (compiles, standard axioms; needs block A's files `P/S45/AlgBranch*.lean` up to `AlgBranchSimple`):
`dgRootsAt_of`, `dgRoots_of : DgRoots MM S3`.
-/

open Finset Circle S3 S3.PV Matrix
open Circle.Trio (KT varT varX)

noncomputable section

namespace S3.O15

variable {m₁ m₂ m₃ : ℕ}

local notation "D" => Idx m₁ m₂ m₃
local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ
local notation "LP" => LaurentPolynomial (MvPolynomial (Idx m₁ m₂ m₃) ℂ)
local notation "𝐓" => LaurentPolynomial.T
local notation "𝐂" => LaurentPolynomial.C

/-- a nonzero polynomial of degree `≤ R` with `R` distinct known roots has no other root -/
theorem root_mem {p : Polynomial ℂ} (hp : p ≠ 0) {R : ℕ} (hdeg : p.natDegree ≤ R) (w : ℕ → ℂ)
    (hw : ∀ s < R, ∀ s' < R, w s = w s' → s = s') (hroot : ∀ s < R, p.eval (w s) = 0) {c : ℂ}
    (hc : p.eval c = 0) : ∃ s < R, c = w s := by
  classical
  set S := (Finset.range R).image w
  have hS : S.card = R := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro s hs s' hs' h
    exact hw s (Finset.mem_range.1 hs) s' (Finset.mem_range.1 hs') h
  have hsub : S ⊆ p.roots.toFinset := fun x hx => by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hroot s (Finset.mem_range.1 hs)
  have hcard : p.roots.toFinset.card ≤ S.card := by
    rw [hS]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans hdeg)
  have hc' : c ∈ S := by
    rw [Finset.eq_of_subset_of_card_le hsub hcard, Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hc
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hc'
  exact ⟨s, Finset.mem_range.1 hs, rfl⟩

/-- evaluation of `ℂ[T^±]` at `u` -/
def evC (u : ℂˣ) : LaurentPolynomial ℂ →+* ℂ := LaurentPolynomial.eval₂ (RingHom.id ℂ) u

theorem evalU_κ (u : ℂˣ) (F : LaurentPolynomial ℂ) :
    evalU (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) u (Orb.κ F) = MvPolynomial.C (evC u F) := by
  have h : (evalU (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) u).comp Orb.κ = (MvPolynomial.C).comp (evC u) := by
    refine Orb.laurent_ext _ _ (fun z => ?_) ?_
    · rw [RingHom.comp_apply, RingHom.comp_apply, Orb.κ, LaurentPolynomial.eval₂_C, Orb.ιL, RingHom.comp_apply,
        evalU_C, evC, LaurentPolynomial.eval₂_C]; rfl
    · rw [RingHom.comp_apply, RingHom.comp_apply, Orb.κ, LaurentPolynomial.eval₂_T, zpow_one, evC,
        LaurentPolynomial.eval₂_T]
      exact evalU_T u 1
  exact congrArg (fun f => f F) h

section

variable (T : Trio m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (hne : ∀ a, (T.digitsOfArc Q clO a).Nonempty)

theorem G0T_evC (u : ℂˣ) (a b : D) : evC u (Orb.G0T T Q clO a b) =
    (u : ℂ) ^ IK.firstDigit T Q clO hne a * (IK.NPoly T Q clO hne b a).eval (u : ℂ) := by
  have hu : (u : ℂ) ≠ 0 := u.ne_zero
  rw [Orb.G0T, IK.NPoly]
  split_ifs
  · rw [map_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have h1 : IK.firstDigit T Q clO hne a ≤ v := IK.firstDigit_le T Q clO hne hv
    rw [map_mul, evC, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, ← zpow_natCast, Int.toNat_of_nonneg (by omega), mul_left_comm,
      ← zpow_add₀ hu, add_sub_cancel, Units.val_zpow_eq_zpow_val]
    rfl
  · simp

include hne in
/-- a nonzero root of `det G` is a root of the determinant of one list block -/
theorem exists_block_root (u : ℂˣ) (hu : evalU u (Dg T Q) = 0) :
    ∃ (l : Fin 3) (_ : {a : D // listOf a = l}), (AlgB.P0 T Q hne l).det.eval (u : ℂ) = 0 := by
  classical
  rw [Dg, evalU_κ, map_eq_zero_iff _ (MvPolynomial.C_injective _ _), RingHom.map_det] at hu
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 hu
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.1 hv0
  have hrow : ∀ a, ∑ b, (IK.NPoly T Q clO hne b a).eval (u : ℂ) * v b = 0 := fun a => by
    have h1 := congrFun hv a
    simp only [mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, G0T_evC T Q hne, mul_assoc,
      ← Finset.mul_sum, Pi.zero_apply] at h1
    exact (mul_eq_zero.1 h1).resolve_left (zpow_ne_zero _ u.ne_zero)
  refine ⟨listOf a₀, ⟨a₀, rfl⟩, ?_⟩
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  refine exists_mulVec_eq_zero_iff.1 ⟨fun i => v i.1, fun h0 => ha₀ (congrFun h0 ⟨a₀, rfl⟩), ?_⟩
  funext i
  simp only [mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, AlgB.P0, Polynomial.coe_evalRingHom,
    Pi.zero_apply]
  rw [← hrow i.1, ← Finset.sum_subtype (Finset.univ.filter fun a : D => listOf a = listOf a₀) (by simp)
    (fun b => (IK.NPoly T Q clO hne b i.1).eval (u : ℂ) * v b)]
  refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
  have hb' : listOf b ≠ listOf i.1 := by
    rw [i.2]; simpa using hb
  rw [IK.NPoly, if_neg hb', Polynomial.eval_zero, zero_mul]

include hne in
/-- `R_l ≤ aQ` -/
theorem Rl_le (hQ : IK.QInt T Q) (hbal : T.Balanced) (l : Fin 3) : (AlgB.Rl T Q hne l : ℝ) ≤ T.A.mass * Q := by
  have h1 := IK.card_digitsOfList T Q hQ l
  have h2 := AlgB.card_digitsOfList T Q hne l
  have h3 := AlgB.card_list (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l
  rw [Finset.card_eq_sum_ones] at h3
  obtain ⟨s0, s1, s2⟩ := IK.sum_filter_list (M := ℝ) (fun a : D =>
    Q * (T.endOf a - T.startOf a) + (if IK.cl l then 1 else -1))
  obtain ⟨c0, c1, c2⟩ := IK.sum_filter_list (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (M := ℕ) (fun _ => 1)
  obtain ⟨hab, hbc⟩ := hbal
  have h2' : ((T.digitsOfList Q clO l).card : ℝ) = AlgB.Rl T Q hne l + Fintype.card {a : D // listOf a = l} := by
    exact_mod_cast h2
  have hA : ∑ x : Fin m₁, (T.A.e x - T.A.b x) = T.A.mass := rfl
  have hB : ∑ x : Fin m₂, (T.B.e x - T.B.b x) = T.B.mass := rfl
  have hC : ∑ x : Fin m₃, (T.C.e x - T.C.b x) = T.C.mass := rfl
  rw [h1] at h2'
  obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by fin_cases l <;> simp
  · rw [c0] at h3
    rw [s0] at h2'
    simp only [Trio.endOf, Trio.startOf, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul, mul_one] at h2' h3
    have h3' : (Fintype.card {a : D // listOf a = 0} : ℝ) = m₁ := by exact_mod_cast h3.symm
    rw [hA] at h2'
    rw [h3'] at h2'
    have : (if IK.cl (0 : Fin 3) = true then (1 : ℝ) else -1) = 1 := by simp [IK.cl]
    rw [this] at h2'
    linarith
  · rw [c1] at h3
    rw [s1] at h2'
    simp only [Trio.endOf, Trio.startOf, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul, mul_one] at h2' h3
    have h3' : (Fintype.card {a : D // listOf a = 1} : ℝ) = m₂ := by exact_mod_cast h3.symm
    rw [hB, ← hab] at h2'
    rw [h3'] at h2'
    have : (if IK.cl (1 : Fin 3) = true then (1 : ℝ) else -1) = 1 := by simp [IK.cl]
    rw [this] at h2'
    linarith
  · rw [c2] at h3
    rw [s2] at h2'
    simp only [Trio.endOf, Trio.startOf, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul, mul_one] at h2' h3
    have h3' : (Fintype.card {a : D // listOf a = 2} : ℝ) = m₃ := by exact_mod_cast h3.symm
    rw [hC, ← hbc, ← hab] at h2'
    rw [h3'] at h2'
    have : (if IK.cl (2 : Fin 3) = true then (1 : ℝ) else -1) = -1 := by simp [IK.cl]
    rw [this] at h2'
    have : (0 : ℝ) ≤ m₃ := Nat.cast_nonneg _
    linarith

include hne in
/-- **the nonzero roots of `det G`** at one frame -/
theorem dgRootsAt_of (hQ : IK.QInt T Q) (hbal : T.Balanced) (L : ℕ) : DgRootsAt T Q L := by
  intro u hu
  obtain ⟨l, i0, hroot⟩ := exists_block_root T Q hne u hu
  have hp : (AlgB.P0 T Q hne l).det ≠ 0 := fun h0 => by
    have := (AlgB.Xl_isUnit T Q hne l).ne_zero
    rw [AlgB.det_Xl T Q hne, h0, map_zero, mul_zero] at this
    exact this rfl
  have hR : AlgB.Rl T Q hne l < Q := by
    have h1 := AlgB.card_digitsOfList_le T Q hne l
    rw [AlgB.card_digitsOfList T Q hne] at h1
    have h2 : 0 < Fintype.card {a : D // listOf a = l} := Fintype.card_pos_iff.2 ⟨i0⟩
    omega
  have hprim : IsPrimitiveRoot (zeta Q) Q := Complex.isPrimitiveRoot_exp Q (NeZero.ne Q)
  obtain ⟨s, hs, hus⟩ := root_mem hp (AlgB.natDegree_det_P0 T Q hne l) (fun s => zeta Q ^ (s : ℤ))
    (fun s hs s' hs' h => by
      simp only [zpow_natCast] at h
      exact hprim.pow_inj (hs.trans hR) (hs'.trans hR) h)
    (fun s hs => AlgB.det_P0_eval T Q hne l i0 s (AlgB.lsum_zero_of_lt T Q hne l hs)) hroot
  rw [zpow_natCast] at hus
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · left; rw [hus, pow_zero]
  · right
    refine ⟨s, ?_, hus⟩
    have h1 : ((s + 1 : ℕ) : ℝ) ≤ T.A.mass * Q := by
      have : ((s + 1 : ℕ) : ℝ) ≤ AlgB.Rl T Q hne l := by exact_mod_cast hs
      exact this.trans (Rl_le T Q hne hQ hbal l)
    have h2 : s + 1 ≤ ⌊T.A.mass * Q⌋₊ := Nat.le_floor h1
    rw [Finset.mem_union, sPts, IK.band, Finset.mem_Icc, Finset.mem_Ioc]
    omega

end

/-- **`DgRoots`** at every gap frame -/
theorem dgRoots_of (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) : DgRoots MM S3 := by
  intro dF L q₀ _ _ η _
  obtain ⟨Qb, hQb⟩ := Orb.exists_big MM.T
  exact ⟨Qb, fun Q _ hQ _ hI k _ _ _ =>
    dgRootsAt_of MM.T Q (Orb.digits_nonempty MM.T Q clO hI (hQb Q hQ)) hI MM.balanced L⟩

end S3.O15

#print axioms S3.O15.dgRoots_of
