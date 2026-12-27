import P.Circle.Tensor
import P.AltRankEven

/-!
# Restricted ranks as matrix ranks

For a matrix `Π` with `Π y ∈ W` for all `y` and `Π y = y` on `W`,
`restrictRank M W = rank (Πᵀ M Π)` (`restrictRank_eq_rank`). The projection `projZ` onto
`E = zeroSum` (subtract list means) is such a matrix over any field of characteristic zero.
-/

open Matrix Module

namespace Fuchs

open Circle

variable {m₁ m₂ m₃ : ℕ} {F : Type*} [Field F]

theorem restrictRank_eq_rank (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) F)
    (W : Submodule F (Idx m₁ m₂ m₃ → F)) (Q : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) F)
    (h1 : ∀ y, Q *ᵥ y ∈ W) (h2 : ∀ y ∈ W, Q *ᵥ y = y) :
    restrictRank M W = (Qᵀ * M * Q).rank := by
  classical
  set R := restrictRad M W
  set A := Qᵀ * M * Q
  -- kernel of `A`
  have hker : LinearMap.ker A.mulVecLin = R ⊔ LinearMap.ker Q.mulVecLin := by
    have hA : ∀ c, A *ᵥ c = 0 ↔ Q *ᵥ c ∈ R := by
      intro c
      constructor
      · intro hc
        refine ⟨h1 c, fun w hw => ?_⟩
        have : w ⬝ᵥ (A *ᵥ c) = 0 := by rw [hc, dotProduct_zero]
        rw [← h2 w hw]
        simpa [A, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] using this
      · intro hc
        funext d
        have := hc.2 (Q *ᵥ Pi.single d 1) (h1 _)
        have e : (A *ᵥ c) d = Pi.single d 1 ⬝ᵥ (A *ᵥ c) := by
          simp [dotProduct, Pi.single_apply]
        rw [Pi.zero_apply, e]
        simpa [A, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] using this
    apply le_antisymm
    · intro c hc
      rw [LinearMap.mem_ker, mulVecLin_apply] at hc
      have hR := (hA c).mp hc
      refine Submodule.mem_sup.mpr ⟨Q *ᵥ c, hR, c - Q *ᵥ c, ?_, by abel⟩
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, h2 _ (h1 c), sub_self]
    · refine sup_le (fun r hr => ?_) (fun k hk => ?_)
      · rw [LinearMap.mem_ker, mulVecLin_apply, hA, h2 r hr.1]; exact hr
      · rw [LinearMap.mem_ker, mulVecLin_apply] at hk ⊢
        rw [hA, hk]; exact R.zero_mem
  have hinf : R ⊓ LinearMap.ker Q.mulVecLin = ⊥ := by
    rw [eq_bot_iff]
    intro r hr'
    obtain ⟨hr, hk⟩ := Submodule.mem_inf.mp hr'
    rw [LinearMap.mem_ker, mulVecLin_apply, h2 r hr.1] at hk
    rw [hk]; exact Submodule.zero_mem _
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq R (LinearMap.ker Q.mulVecLin)
  rw [hinf, finrank_bot, add_zero, ← hker] at hsup
  have hrange : LinearMap.range Q.mulVecLin = W := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩; exact h1 y
    · intro y hy; exact ⟨y, h2 y hy⟩
  have hn1 := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
  have hn2 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [hrange] at hn1
  rw [finrank_range_mulVecLin] at hn2
  have hRW : finrank F R ≤ finrank F W := Submodule.finrank_mono (fun r hr => hr.1)
  show finrank F W - finrank F R = A.rank
  omega


/-- number of coordinates in list `l` -/
def cnt (l : Fin 3) : ℕ := (Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = l)).card

/-- the projection onto `E` subtracting list means -/
def projZ (F : Type*) [Field F] : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) F := fun v w =>
  (if v = w then 1 else 0) -
    if listOf v = listOf w then ((cnt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (listOf v) : ℕ) : F)⁻¹ else 0

theorem projZ_mulVec_apply (y : Idx m₁ m₂ m₃ → F) (v : Idx m₁ m₂ m₃) :
    (projZ F *ᵥ y) v = y v - ((cnt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) (listOf v) : ℕ) : F)⁻¹ *
      ∑ w ∈ Finset.univ.filter (fun w => listOf w = listOf v), y w := by
  classical
  simp only [mulVec, dotProduct, projZ, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : listOf v = listOf w
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero]

theorem mem_zeroSum_iff' (y : Idx m₁ m₂ m₃ → F) :
    y ∈ zeroSum (F := F) ↔ ∀ l, ∑ w ∈ Finset.univ.filter (fun w => listOf w = l), y w = 0 := by
  simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker]
  rfl

theorem projZ_mulVec_mem [CharZero F] (y : Idx m₁ m₂ m₃ → F) : projZ F *ᵥ y ∈ zeroSum (F := F) := by
  classical
  rw [mem_zeroSum_iff']
  intro l
  have e : ∀ v ∈ Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = l),
      (projZ F *ᵥ y) v = y v - ((cnt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l : ℕ) : F)⁻¹ *
        ∑ w ∈ Finset.univ.filter (fun w => listOf w = l), y w := by
    intro v hv
    rw [projZ_mulVec_apply, (Finset.mem_filter.mp hv).2]
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  by_cases h0 : cnt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l = 0
  · have : Finset.univ.filter (fun w : Idx m₁ m₂ m₃ => listOf w = l) = ∅ :=
      Finset.card_eq_zero.mp h0
    rw [this]; simp
  · have hc : ((cnt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l : ℕ) : F) ≠ 0 := by exact_mod_cast h0
    change _ - ((cnt (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l : ℕ) : F) * _ = _
    field_simp
    ring

theorem projZ_mulVec_of_mem (y : Idx m₁ m₂ m₃ → F) (hy : y ∈ zeroSum (F := F)) :
    projZ F *ᵥ y = y := by
  funext v
  rw [projZ_mulVec_apply, (mem_zeroSum_iff' y).mp hy, mul_zero, sub_zero]

theorem restrictRank_zeroSum_eq_rank [CharZero F] (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) F) :
    restrictRank M zeroSum = ((projZ F)ᵀ * M * projZ F).rank :=
  restrictRank_eq_rank M _ _ projZ_mulVec_mem projZ_mulVec_of_mem

/-- an antisymmetric matrix has even rank (leaf (h)), over a field of characteristic zero -/
theorem even_rank_of_antisymm' [CharZero F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι F) (hM : ∀ v w, M w v = -M v w) : Even M.rank := by
  set B : LinearMap.BilinForm F (ι → F) := Matrix.toLinearMap₂' F M
  have hB : B.IsAlt := by
    intro v
    show Matrix.toLinearMap₂' F M v v = 0
    rw [Matrix.toLinearMap₂'_apply']
    have h : v ⬝ᵥ (M *ᵥ v) = -(v ⬝ᵥ (M *ᵥ v)) := by
      simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [hM]; ring
    have h2 : (2 : F) * (v ⬝ᵥ (M *ᵥ v)) = 0 := by linear_combination h
    simpa using h2
  have h := even_finrank_sub_finrank_ker B hB
  have hker : LinearMap.ker B = LinearMap.ker Mᵀ.mulVecLin := by
    ext u
    simp only [LinearMap.mem_ker]
    constructor
    · intro hu
      funext w
      have := congrArg (fun f => f (Pi.single w 1)) hu
      simp only [B, Matrix.toLinearMap₂'_apply', LinearMap.zero_apply] at this
      have e : (Mᵀ.mulVecLin u) w = u ⬝ᵥ (M *ᵥ Pi.single w 1) := by
        simp [mulVec, dotProduct, Pi.single_apply, mul_comm, vecMul]
      rw [Pi.zero_apply, e]; exact this
    · intro hu
      refine LinearMap.ext fun w => ?_
      show Matrix.toLinearMap₂' F M u w = 0
      rw [Matrix.toLinearMap₂'_apply', dotProduct_mulVec, ← mulVec_transpose]
      have : Mᵀ *ᵥ u = 0 := hu
      rw [this, zero_dotProduct]
  have hrn := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
  rw [finrank_range_mulVecLin, rank_transpose] at hrn
  rw [hker] at h
  have : Module.finrank F (ι → F) - Module.finrank F (LinearMap.ker Mᵀ.mulVecLin) = M.rank := by
    omega
  rwa [this] at h

theorem even_restrictRank [CharZero F] (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) F)
    (hM : ∀ v w, M w v = -M v w) : Even (restrictRank M zeroSum) := by
  classical
  rw [restrictRank_zeroSum_eq_rank]
  refine even_rank_of_antisymm' _ fun v w => ?_
  simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hM]; ring

/-- the Levi-Civita symbol on the three lists, over `F` -/
def lcF : Fin 3 → Fin 3 → Fin 3 → F :=
  ![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]], ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]],
    ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]]

theorem Jform_eq_lcF (u v w : Idx m₁ m₂ m₃) :
    (Jform (F := F)) u v w = lcF (listOf u) (listOf v) (listOf w) := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases w with i'' | j'' | k'' <;>
    simp [Jform, altExtend, listOf, lcF]

theorem sum_listOf_mul_eq_zero (f : Fin 3 → F) {c : Idx m₁ m₂ m₃ → F} (hc : c ∈ zeroSum (F := F)) :
    ∑ x, f (listOf x) * c x = 0 := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ listOf]
  refine Finset.sum_eq_zero fun l _ => ?_
  have e : ∀ x ∈ Finset.univ.filter (fun x : Idx m₁ m₂ m₃ => listOf x = l),
      f (listOf x) * c x = f l * c x := fun x hx => by rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, (mem_zeroSum_iff' c).mp hc l, mul_zero]

theorem altExtend_sep (α : Fin m₁ → F) (β : Fin m₂ → F) (γ : Fin m₃ → F) (u v x : Idx m₁ m₂ m₃) :
    altExtend (fun i j k => α i + β j + γ k) u v x =
      Jform u v x * (Sum.elim α (Sum.elim β γ) u + Sum.elim α (Sum.elim β γ) v +
        Sum.elim α (Sum.elim β γ) x) := by
  rcases u with i | j | k <;> rcases v with i' | j' | k' <;> rcases x with i'' | j'' | k'' <;>
    simp [Jform, altExtend] <;> ring

/-- a separable alternating form vanishes on `E × E × E` -/
theorem sum_altExtend_sep_eq_zero (α : Fin m₁ → F) (β : Fin m₂ → F) (γ : Fin m₃ → F)
    {a b c : Idx m₁ m₂ m₃ → F} (hb : b ∈ zeroSum (F := F)) (hc : c ∈ zeroSum (F := F)) :
    ∑ u, ∑ v, ∑ x, altExtend (fun i j k => α i + β j + γ k) u v x * a u * b v * c x = 0 := by
  set h := Sum.elim α (Sum.elim β γ)
  refine Finset.sum_eq_zero fun u _ => ?_
  have e : ∀ v x, altExtend (fun i j k => α i + β j + γ k) u v x * a u * b v * c x =
      (lcF (listOf u) (listOf v) (listOf x) * ((h u + h v) * a u * b v)) * c x +
        (lcF (listOf u) (listOf v) (listOf x) * (a u * (h x * c x))) * b v := fun v x => by
    rw [altExtend_sep, Jform_eq_lcF]; ring
  simp only [e, Finset.sum_add_distrib]
  rw [Finset.sum_eq_zero fun v _ => sum_listOf_mul_eq_zero
    (fun l => lcF (listOf u) (listOf v) l * ((h u + h v) * a u * b v)) hc, zero_add, Finset.sum_comm]
  exact Finset.sum_eq_zero fun x _ => sum_listOf_mul_eq_zero
    (fun l => lcF (listOf u) l (listOf x) * (a u * (h x * c x))) hb

end Fuchs
