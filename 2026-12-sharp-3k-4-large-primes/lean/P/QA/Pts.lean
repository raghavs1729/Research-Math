import P.AltRankEven
import P.Linalg.Claim1
import P.Linalg.LocalTest
import P.Linalg.Specialize
import P.QA.Lin

/-! # QA/Pts — the trio at points of `E` of maximal rank; Q13 first identities at every such point. -/

-- ===== from Tri.lean =====
/-!
# QA/Tri — the trilinear form of a tensor over any field, and the generic facts at points of `E`

`the trio τ : D → D → D → L` (trilinear map). For a trio with `2r ≤ 2k + 2` and any field `L ⊇ ℂ`:

* `restrictRank_le_twoK_gen`: `rank (ι_v S|_{E×E}) ≤ 2k` for every `v ∈ E` (over `L`);
* `S_rad_eq_zero`: if the rank is `2k` then `S(v, H_v, D) = 0` (`j = 0` at every such point);
* `finrank_range_le_adjoin`: `rank (ι_v S)` on `E + L·l` is `≤ 2k`, for every `v ∈ E`, `l ∈ D`.
These are what replaces "generic `v`" in quarter/second.md l.13–80.
-/

open Matrix Module Circle

noncomputable section

namespace QA

instance instCharZeroKx {m₁ m₂ m₃ : ℕ} : CharZero (Kx m₁ m₂ m₃) :=
  charZero_of_injective_algebraMap (algebraMap ℂ _).injective

variable {m₁ m₂ m₃ : ℕ} {L : Type} [Field L]

/-- contraction as a linear map -/
def ctrL (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → L) :
    (Idx m₁ m₂ m₃ → L) →ₗ[L] Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) L where
  toFun := contract τ
  map_add' x y := contract_add τ x y
  map_smul' s x := contract_smul τ x s

/-- the trilinear form of a tensor -/
def tri (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → L) :
    (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L) →ₗ[L] L :=
  (Matrix.toLinearMap₂' L).toLinearMap ∘ₗ ctrL τ

theorem tri_apply (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → L)
    (a b c : Idx m₁ m₂ m₃ → L) : tri τ a b c = b ⬝ᵥ (contract τ a *ᵥ c) :=
  Matrix.toLinearMap₂'_apply' _ _ _

theorem tri_eq_sum (τ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → L)
    (a b c : Idx m₁ m₂ m₃ → L) : tri τ a b c = ∑ i, ∑ j, ∑ k, a i * b j * c k * τ i j k := by
  rw [tri_apply]
  simp only [dotProduct, mulVec, contract, Finset.mul_sum, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

section Alt

variable (g : Fin m₁ → Fin m₂ → Fin m₃ → L)

theorem tri_swap23 (a b c : Idx m₁ m₂ m₃ → L) :
    tri (altExtend g) a b c = -tri (altExtend g) a c b := by
  simp only [tri_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
    rw [altExtend_swap23]; ring

theorem tri_swap12 (a b c : Idx m₁ m₂ m₃ → L) :
    tri (altExtend g) a b c = -tri (altExtend g) b a c := by
  simp only [tri_eq_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by rw [altExtend_swap12]; ring

/-- two arguments on one list -/
theorem tri_same_list {i : Fin 3} {a b : Idx m₁ m₂ m₃ → L} (ha : a ∈ onList i) (hb : b ∈ onList i)
    (c : Idx m₁ m₂ m₃ → L) : tri (altExtend g) a b c = 0 := by
  rw [tri_eq_sum]
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => ?_
  by_cases hu : listOf u = i
  · by_cases hv : listOf v = i
    · have : altExtend g u v w = 0 := by
        rcases u with u | u | u <;> rcases v with v | v | v <;>
          simp only [listOf] at hu hv <;>
          first
          | (exfalso; rw [← hv] at hu; revert hu; decide)
          | (rcases w with w | w | w <;> rfl)
      rw [this, mul_zero]
    · rw [hb v hv]; ring
  · rw [ha u hu]; ring

variable [CharZero L]

theorem tri_self12 (a c : Idx m₁ m₂ m₃ → L) : tri (altExtend g) a a c = 0 := by
  have h := tri_swap12 g a a c
  have h2 : (2 : L) * tri (altExtend g) a a c = 0 := by linear_combination h
  simpa using h2

theorem tri_self23 (a c : Idx m₁ m₂ m₃ → L) : tri (altExtend g) a c c = 0 := by
  have h := tri_swap23 g a c c
  have h2 : (2 : L) * tri (altExtend g) a c c = 0 := by linear_combination h
  simpa using h2

theorem tri_self13 (a c : Idx m₁ m₂ m₃ → L) : tri (altExtend g) a c a = 0 := by
  rw [tri_swap23, tri_self12, neg_zero]

end Alt

/-! ### restriction to a subspace -/

/-- `ι_v` of a trilinear form on `W × W` -/
def res (B : (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L) →ₗ[L] L)
    (W : Submodule L (Idx m₁ m₂ m₃ → L)) : W →ₗ[L] W →ₗ[L] L :=
  B.compl₁₂ W.subtype W.subtype

theorem res_apply (B : (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L) →ₗ[L] L)
    (W : Submodule L (Idx m₁ m₂ m₃ → L)) (x y : W) : res B W x y = B x y := rfl

/-- the radical of `ι_v` on `W` -/
theorem ker_res (g : Fin m₁ → Fin m₂ → Fin m₃ → L) (v : Idx m₁ m₂ m₃ → L)
    (W : Submodule L (Idx m₁ m₂ m₃ → L)) :
    (LinearMap.ker (res (tri (altExtend g) v) W)).map W.subtype =
      restrictRad (contract (altExtend g) v) W := by
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.subtype_apply, Subtype.exists,
    exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨hy, h⟩
    refine ⟨hy, fun w hw => ?_⟩
    have := congrArg (fun f => f ⟨w, hw⟩) h
    simp only [res_apply, LinearMap.zero_apply] at this
    rw [← tri_apply, tri_swap23, this, neg_zero]
  · rintro ⟨hy, h⟩
    refine ⟨hy, LinearMap.ext fun w => ?_⟩
    rw [res_apply, LinearMap.zero_apply, tri_swap23, tri_apply, h w w.2, neg_zero]

theorem finrank_ker_res (g : Fin m₁ → Fin m₂ → Fin m₃ → L) (v : Idx m₁ m₂ m₃ → L)
    (W : Submodule L (Idx m₁ m₂ m₃ → L)) :
    finrank L (LinearMap.ker (res (tri (altExtend g) v) W)) =
      finrank L (restrictRad (contract (altExtend g) v) W) := by
  rw [← ker_res]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W.subtype W.injective_subtype _))

theorem finrank_range_res (g : Fin m₁ → Fin m₂ → Fin m₃ → L) (v : Idx m₁ m₂ m₃ → L)
    (W : Submodule L (Idx m₁ m₂ m₃ → L)) :
    finrank L (LinearMap.range (res (tri (altExtend g) v) W)) =
      restrictRank (contract (altExtend g) v) W := by
  have h := LinearMap.finrank_range_add_finrank_ker (res (tri (altExtend g) v) W)
  rw [finrank_ker_res] at h
  rw [restrictRank]; omega

theorem even_restrictRank [CharZero L] (g : Fin m₁ → Fin m₂ → Fin m₃ → L) (v : Idx m₁ m₂ m₃ → L)
    (W : Submodule L (Idx m₁ m₂ m₃ → L)) : Even (restrictRank (contract (altExtend g) v) W) := by
  have hB : (res (tri (altExtend g) v) W).IsAlt := fun x => tri_self23 g v x
  have h := even_finrank_sub_finrank_ker (res (tri (altExtend g) v) W) hB
  rwa [finrank_ker_res] at h

/-! ### points of `E` -/

section Points

variable [Algebra ℂ L] [Algebra ℝ L] [CharZero L] (T : Trio m₁ m₂ m₃)

/-- `S` over `L` -/
abbrev S3 : (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L) →ₗ[L] L :=
  tri (T.Sexp (F := L))

variable {T}

/-- the local test at every point of `E` over `L` -/
theorem localTest_bound (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (hr : twoR T ≤ twoK T + 2)
    {v : Idx m₁ m₂ m₃ → L} (hv : v ∈ zeroSum) :
    restrictRank (contract (T.Sexp (F := L)) v) zeroSum + 2 * jOf T v + 2 * ((3 - jOf T v) / 2) ≤
      twoK T + 2 := by
  rw [← localTest_rank_proof T v hv h₁ h₂ h₃]
  have hle : sSup {n | ∃ p, n = (contract (T.Sexp (F := L)) v + contract Jform p).rank} ≤
      twoR T := by
    apply csSup_le
    · exact ⟨_, 0, rfl⟩
    rintro n ⟨p, rfl⟩
    exact localTest_le_twoR_gen_proof T v p hv
  exact hle.trans hr

theorem restrictRank_le_twoK_gen (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃)
    (hr : twoR T ≤ twoK T + 2) {v : Idx m₁ m₂ m₃ → L} (hv : v ∈ zeroSum) :
    restrictRank (contract (T.Sexp (F := L)) v) zeroSum ≤ twoK T := by
  have := localTest_bound h₁ h₂ h₃ hr hv
  omega

/-- `j = 0` at every point of maximal rank: `S(v, H_v, D) = 0` -/
theorem S_rad_eq_zero (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (hr : twoR T ≤ twoK T + 2)
    {v : Idx m₁ m₂ m₃ → L} (hv : v ∈ zeroSum)
    (hmax : restrictRank (contract (T.Sexp (F := L)) v) zeroSum = twoK T)
    {h : Idx m₁ m₂ m₃ → L} (hh : h ∈ restrictRad (contract (T.Sexp (F := L)) v) zeroSum)
    (d : Idx m₁ m₂ m₃ → L) : S3 T v h d = 0 := by
  have hb := localTest_bound h₁ h₂ h₃ hr hv
  have hj : jOf T v = 0 := by omega
  rw [jOf, Submodule.finrank_eq_zero] at hj
  have h0 : (contract (T.Sexp (F := L)) v)ᵀ *ᵥ h = 0 := by
    have : (contract (T.Sexp (F := L)) v)ᵀ.mulVecLin h ∈ Submodule.map
      (contract (T.Sexp (F := L)) v)ᵀ.mulVecLin
      (restrictRad (contract (T.Sexp (F := L)) v) zeroSum) := ⟨h, hh, rfl⟩
    rw [hj, Submodule.mem_bot] at this
    exact this
  rw [tri_apply, dotProduct_mulVec, ← mulVec_transpose, h0, zero_dotProduct]

/-- `ι_v S` on `E + L·l` has rank at most `2k` -/
theorem finrank_range_le_adjoin (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (hr : twoR T ≤ twoK T + 2)
    {v : Idx m₁ m₂ m₃ → L} (hv : v ∈ zeroSum) (l : Idx m₁ m₂ m₃ → L) :
    finrank L (LinearMap.range (res (S3 T v) (zeroSum ⊔ L ∙ l))) ≤ twoK T := by
  set E : Submodule L (Idx m₁ m₂ m₃ → L) := zeroSum
  set W := E ⊔ L ∙ l
  set g : Fin m₁ → Fin m₂ → Fin m₃ → L := fun i j k =>
    algebraMap ℝ L (T.A.b i + T.B.b j + T.C.b k - T.K i j k)
  change finrank L (LinearMap.range (res (tri (altExtend g) v) W)) ≤ _
  rw [finrank_range_res]
  have hbd : restrictRank (contract (altExtend g) v) E ≤ twoK T :=
    restrictRank_le_twoK_gen h₁ h₂ h₃ hr hv
  have hW : finrank L W ≤ finrank L E + 1 := by
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
    gcongr; exact (finrank_span_le_card _).trans (by simp)
  have hle : finrank L (restrictRad (contract (altExtend g) v) E) ≤ finrank L E :=
    Submodule.finrank_mono fun x hx => hx.1
  have hevE := even_restrictRank g v E
  have hevW := even_restrictRank g v W
  -- the radical on `W` meets `E` in at least `rad E` cut by one functional
  set ρE := restrictRad (contract (altExtend g) v) E
  set ρW := restrictRad (contract (altExtend g) v) W
  have hsub : ∀ x ∈ ρE, tri (altExtend g) v x l = 0 → x ∈ ρW := by
    intro x hx hxl
    refine ⟨Submodule.mem_sup_left hx.1, fun w hw => ?_⟩
    obtain ⟨e, he, y, hy, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [add_dotProduct, hx.2 e he, smul_dotProduct, ← tri_apply, tri_swap23, hxl]; simp
  by_cases hmax : restrictRank (contract (altExtend g) v) E = twoK T
  · -- maximal rank: the whole of `rad E` survives, and parity
    have h1 : ρE ≤ ρW := fun x hx => hsub x hx (S_rad_eq_zero h₁ h₂ h₃ hr hv hmax hx l)
    have h2 := Submodule.finrank_mono h1
    have h3 : restrictRank (contract (altExtend g) v) W ≤ twoK T + 1 := by
      rw [← hmax]; change finrank L W - finrank L ρW ≤ finrank L E - finrank L ρE + 1; omega
    rw [hmax] at hevE
    obtain ⟨a, ha⟩ := hevE; obtain ⟨b, hb⟩ := hevW
    omega
  · have hk := even_restrictRank (fun i j k => algebraMap ℝ (Kx m₁ m₂ m₃)
      (T.A.b i + T.B.b j + T.C.b k - T.K i j k)) genE zeroSum
    change Even (twoK T) at hk
    have h2 : finrank L ρE ≤ finrank L ρW + 1 := by
      set φ : (Idx m₁ m₂ m₃ → L) →ₗ[L] L := (tri (altExtend g) v).flip l
      have a1 := finrank_map_add_inf_ker φ ρE
      have a2 : finrank L (ρE.map φ) ≤ 1 := (Submodule.finrank_le _).trans (by simp)
      have a3 : finrank L (ρE ⊓ LinearMap.ker φ : Submodule L _) ≤ finrank L ρW :=
        Submodule.finrank_mono fun x hx => hsub x hx.1 hx.2
      omega
    have h3 : restrictRank (contract (altExtend g) v) W ≤
        restrictRank (contract (altExtend g) v) E + 2 := by
      change finrank L W - finrank L ρW ≤ finrank L E - finrank L ρE + 2; omega
    obtain ⟨a, ha⟩ := hevE; obtain ⟨b, hb⟩ := hk
    omega

end Points

end QA

-- ===== from First.lean =====
/-!
# QA/First — Q13, first identities (quarter/second.md l.40–80; w3-second.tex `lem:w3-K`)

At any point `v ∈ E` over a field `L ⊇ ℂ` where `rank (ι_v S|_{E×E}) = 2k` (hypothesis `MaxPt`):
`H = rad`, `K = {l : S(v, l, E) = 0}`, `K ∩ E = H`, `u K = L³`, `S(H, K, E) = 0`, the operators `A_l`
(`RepL`), their self-adjointness, `[A_h, A_l] ≡ 0 mod H`, and `P_i l ≡ A_l P_i v mod K`.
The two differentiations of the source are replaced by `core_bilin` on `E + L·l`.
-/

open Matrix Module Circle

noncomputable section

set_option linter.unusedSectionVars false

namespace QA

variable {m₁ m₂ m₃ : ℕ} {L : Type} [Field L] [Algebra ℂ L] [Algebra ℝ L] [CharZero L]

/-- `E` over `L` -/
abbrev EL (m₁ m₂ m₃ : ℕ) (L : Type) [Field L] : Submodule L (Idx m₁ m₂ m₃ → L) := zeroSum

/-- `v ∈ E` has maximal rank -/
structure MaxPt (T : Trio m₁ m₂ m₃) (v : Idx m₁ m₂ m₃ → L) : Prop where
  h₁ : 0 < m₁
  h₂ : 0 < m₂
  h₃ : 0 < m₃
  hr : twoR T ≤ twoK T + 2
  mem : v ∈ EL m₁ m₂ m₃ L
  max : restrictRank (contract (T.Sexp (F := L)) v) zeroSum = twoK T

variable (T : Trio m₁ m₂ m₃) (v : Idx m₁ m₂ m₃ → L)

/-- `H_v` -/
def HL : Submodule L (Idx m₁ m₂ m₃ → L) := restrictRad (contract (T.Sexp (F := L)) v) zeroSum

/-- `K_v` -/
def KL : Submodule L (Idx m₁ m₂ m₃ → L) where
  carrier := {l | ∀ e ∈ EL m₁ m₂ m₃ L, S3 T v l e = 0}
  zero_mem' := fun e _ => by simp
  add_mem' := fun ha hb e he => by rw [map_add, LinearMap.add_apply, ha e he, hb e he, add_zero]
  smul_mem' := fun c x hx e he => by rw [map_smul, LinearMap.smul_apply, hx e he, smul_zero]

/-- `A` represents `A_l` on `E` -/
def RepL (l : Idx m₁ m₂ m₃ → L) (A : (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L)) : Prop :=
  ∀ p ∈ EL m₁ m₂ m₃ L, A p ∈ EL m₁ m₂ m₃ L ∧ ∀ q ∈ EL m₁ m₂ m₃ L, S3 T v (A p) q = S3 T l p q

variable {T v}

omit [Algebra ℂ L] [CharZero L] in
theorem S_swap23 (a b c : Idx m₁ m₂ m₃ → L) : S3 T a b c = -S3 T a c b := tri_swap23 _ a b c

omit [Algebra ℂ L] [CharZero L] in
theorem S_swap12 (a b c : Idx m₁ m₂ m₃ → L) : S3 T a b c = -S3 T b a c := tri_swap12 _ a b c

omit [Algebra ℂ L] in
theorem S_self23 (a c : Idx m₁ m₂ m₃ → L) : S3 T a c c = 0 := tri_self23 _ a c

omit [Algebra ℂ L] in
theorem S_self12 (a c : Idx m₁ m₂ m₃ → L) : S3 T a a c = 0 := tri_self12 _ a c

omit [Algebra ℂ L] [CharZero L] in
theorem mem_KL {l : Idx m₁ m₂ m₃ → L} : l ∈ KL T v ↔ ∀ e ∈ EL m₁ m₂ m₃ L, S3 T v l e = 0 := Iff.rfl

omit [Algebra ℂ L] [CharZero L] in
theorem mem_HL {h : Idx m₁ m₂ m₃ → L} :
    h ∈ HL T v ↔ h ∈ EL m₁ m₂ m₃ L ∧ ∀ e ∈ EL m₁ m₂ m₃ L, S3 T v h e = 0 := by
  refine and_congr Iff.rfl (forall₂_congr fun e _ => ?_)
  rw [S_swap23, tri_apply, neg_eq_zero]

omit [Algebra ℂ L] [CharZero L] in
/-- `K ∩ E = H` -/
theorem mem_K_and_E {l : Idx m₁ m₂ m₃ → L} : (l ∈ KL T v ∧ l ∈ EL m₁ m₂ m₃ L) ↔ l ∈ HL T v := by
  rw [mem_HL, mem_KL, and_comm]

omit [Algebra ℂ L] [CharZero L] in
theorem HL_le_KL : HL T v ≤ KL T v := fun _ h => (mem_K_and_E.mpr h).1

omit [Algebra ℂ L] [CharZero L] in
theorem HL_le_EL : HL T v ≤ EL m₁ m₂ m₃ L := fun _ h => (mem_K_and_E.mpr h).2

omit [Algebra ℂ L] in
theorem v_mem_HL (hv : v ∈ EL m₁ m₂ m₃ L) : v ∈ HL T v :=
  mem_HL.mpr ⟨hv, fun e _ => S_self12 v e⟩

omit [Algebra ℂ L] in
/-- a linear family of functionals on `E` vanishing on `H` is represented by `ι_v S` -/
theorem exists_rep (Φ : (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L) →ₗ[L] L)
    (hΦ : ∀ p ∈ EL m₁ m₂ m₃ L, ∀ h ∈ HL T v, Φ p h = 0) :
    ∃ A : (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L), (∀ p, A p ∈ EL m₁ m₂ m₃ L) ∧
      ∀ p ∈ EL m₁ m₂ m₃ L, ∀ q ∈ EL m₁ m₂ m₃ L, S3 T v (A p) q = Φ p q := by
  set E := EL m₁ m₂ m₃ L
  set ω := res (S3 T v) E
  have hflip : ω.flip = -ω := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    exact S_swap23 v (y : Idx m₁ m₂ m₃ → L) x
  have hran : LinearMap.range ω = (LinearMap.ker ω).dualAnnihilator := by
    rw [LinearMap.dualAnnihilator_ker_eq_range_flip, hflip, LinearMap.range_neg]
  set Ψ : E →ₗ[L] Module.Dual L E := res Φ E
  have hΨ : ∀ p : E, Ψ p ∈ LinearMap.range ω := by
    intro p
    rw [hran, Submodule.mem_dualAnnihilator]
    intro h hh
    refine hΦ p p.2 h (mem_HL.mpr ⟨h.2, fun e he => ?_⟩)
    have := congrArg (fun f => f ⟨e, he⟩) (LinearMap.mem_ker.mp hh)
    exact this
  obtain ⟨B, hB⟩ := Module.projective_lifting_property ω.rangeRestrict (Ψ.codRestrict _ hΨ)
    ω.surjective_rangeRestrict
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective E.subtype (Submodule.ker_subtype E)
  refine ⟨E.subtype ∘ₗ B ∘ₗ π, fun p => (B (π p)).2, fun p hp q hq => ?_⟩
  have hπp : π p = ⟨p, hp⟩ := congrArg (fun f => f ⟨p, hp⟩) hπ
  have h1 := congrArg (fun f => ((f ⟨p, hp⟩ : LinearMap.range ω) : Module.Dual L E) ⟨q, hq⟩) hB
  simp only [LinearMap.comp_apply, hπp]
  exact h1

/-- one functional -/
theorem exists_rep_one (φ : (Idx m₁ m₂ m₃ → L) →ₗ[L] L) (hφ : ∀ h ∈ HL T v, φ h = 0) :
    ∃ y ∈ EL m₁ m₂ m₃ L, ∀ q ∈ EL m₁ m₂ m₃ L, S3 T v y q = φ q := by
  by_cases hE : ∃ p ∈ EL m₁ m₂ m₃ L, p ≠ 0
  · obtain ⟨p, hp, hp0⟩ := hE
    obtain ⟨f, hf⟩ : ∃ f : Module.Dual L (Idx m₁ m₂ m₃ → L), f p = 1 := by
      have h := mt (Module.forall_dual_apply_eq_zero_iff L p).mp hp0
      push Not at h
      obtain ⟨f, hf⟩ := h
      exact ⟨(f p)⁻¹ • f, by simp [hf]⟩
    obtain ⟨A, hA, hA'⟩ := exists_rep (T := T) (v := v) (f.smulRight φ) (fun p _ h hh => by
      simp [hφ h hh])
    exact ⟨A p, hA p, fun q hq => by rw [hA' p hp q hq]; simp [hf]⟩
  · push Not at hE
    exact ⟨0, Submodule.zero_mem _, fun q hq => by rw [hE q hq]; simp⟩

section MaxPt

variable (M : MaxPt T v)
include M

/-- `S(v, H, D) = 0` -/
theorem MaxPt.rad_zero {h : Idx m₁ m₂ m₃ → L} (hh : h ∈ HL T v) (d : Idx m₁ m₂ m₃ → L) :
    S3 T v h d = 0 := S_rad_eq_zero M.h₁ M.h₂ M.h₃ M.hr M.mem M.max hh d

/-- `u K = L³` -/
theorem MaxPt.exists_sum (c : Fin 3 → L) : ∃ l ∈ KL T v, ∀ i, listSum i l = c i := by
  obtain ⟨d, hd⟩ := uvec_surjective (F := L) M.h₁ M.h₂ M.h₃ c
  obtain ⟨y, hy, hy'⟩ := exists_rep_one (T := T) (v := v) (S3 T v d) (fun h hh => by
    rw [S_swap23, M.rad_zero hh, neg_zero])
  refine ⟨d - y, fun e he => ?_, fun i => ?_⟩
  · rw [map_sub, LinearMap.sub_apply, hy' e he, sub_self]
  · have h1 : listSum i y = 0 := by
      have := uvec_of_mem hy; exact congrFun this i
    rw [map_sub, h1, sub_zero]; exact congrFun hd i

/-- the core at `v` on `E + L·l`, in the direction `w ∈ E` -/
theorem MaxPt.core {l : Idx m₁ m₂ m₃ → L} (hl : l ∈ KL T v) {h : Idx m₁ m₂ m₃ → L}
    (hh : h ∈ HL T v) {w : Idx m₁ m₂ m₃ → L} (hw : w ∈ EL m₁ m₂ m₃ L) :
    S3 T w h l = 0 ∧ ∀ y ∈ EL m₁ m₂ m₃ L, ∀ z ∈ EL m₁ m₂ m₃ L,
      (∀ q ∈ EL m₁ m₂ m₃ L, S3 T v y q = S3 T w h q) →
      (∀ q ∈ EL m₁ m₂ m₃ L, S3 T v z q = S3 T w l q) → S3 T v y z = 0 := by
  have : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  set E := EL m₁ m₂ m₃ L
  set W : Submodule L (Idx m₁ m₂ m₃ → L) := E ⊔ L ∙ l
  have hEW : E ≤ W := le_sup_left
  have hlW : l ∈ W := Submodule.mem_sup_right (Submodule.mem_span_singleton_self l)
  have hadd : ∀ s : L, res (S3 T v) W + s • res (S3 T w) W = res (S3 T (v + s • w)) W := fun s => by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, res_apply, map_add, map_smul]
  have hrE : finrank L (LinearMap.range (res (S3 T v) E)) = twoK T :=
    (finrank_range_res _ v E).trans M.max
  have hrW : twoK T ≤ finrank L (LinearMap.range (res (S3 T v) W)) := by
    rw [← hrE]
    set ρ : (W →ₗ[L] L) →ₗ[L] (E →ₗ[L] L) := (Submodule.inclusion hEW).dualMap
    have hle : LinearMap.range (res (S3 T v) E) ≤ (LinearMap.range (res (S3 T v) W)).map ρ := by
      rintro _ ⟨x, rfl⟩
      exact ⟨_, ⟨Submodule.inclusion hEW x, rfl⟩, LinearMap.ext fun y => rfl⟩
    exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)
  have hext : ∀ x ∈ W, (∀ q ∈ E, S3 T v x q = 0) → S3 T v x l = 0 →
      ∀ y : W, S3 T v x y = 0 := by
    intro x _ h1 h2 y
    obtain ⟨e, he, y', hy', hyy⟩ := Submodule.mem_sup.mp y.2
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy'
    rw [← hyy, map_add, map_smul, h1 e he, h2, smul_zero, add_zero]
  have c := core_bilin (res (S3 T v) W) (res (S3 T w) W) (fun x y => S_swap23 v x y)
    (fun x y => S_swap23 w x y) (fun s => by
      rw [hadd]
      exact (finrank_range_le_adjoin M.h₁ M.h₂ M.h₃ M.hr
        (Submodule.add_mem _ M.mem (Submodule.smul_mem _ s hw)) l).trans hrW)
    ⟨h, hEW (HL_le_EL hh)⟩ ⟨l, hlW⟩
    (LinearMap.ext fun y => M.rad_zero hh y)
    (LinearMap.ext fun y => hext l hlW hl (S_self23 v l) y)
  have c1 : S3 T w h l = 0 := c.1
  refine ⟨c1, fun y hy z hz hy' hz' => ?_⟩
  refine c.2 ⟨y, hEW hy⟩ ⟨z, hEW hz⟩ (LinearMap.ext fun q => ?_) (LinearMap.ext fun q => ?_)
  · obtain ⟨e, he, q', hq', hqq⟩ := Submodule.mem_sup.mp q.2
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hq'
    change S3 T v y q = S3 T w h q
    rw [← hqq, map_add, map_add, map_smul, map_smul, hy' e he, S_swap23 v y l, hl y hy, c1]
    simp
  · obtain ⟨e, he, q', hq', hqq⟩ := Submodule.mem_sup.mp q.2
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hq'
    change S3 T v z q = S3 T w l q
    rw [← hqq, map_add, map_add, map_smul, map_smul, hz' e he, S_swap23 v z l, hl z hz, S_self23 w l]
    simp

/-- (2) `S(h, l, E) = 0` -/
theorem MaxPt.HKE {h l e : Idx m₁ m₂ m₃ → L} (hh : h ∈ HL T v) (hl : l ∈ KL T v)
    (he : e ∈ EL m₁ m₂ m₃ L) : S3 T h l e = 0 := by
  have := (M.core hl hh he).1
  rw [S_swap23 h l e, S_swap12 h e l, this]; simp

/-- `A_l` exists for `l ∈ K` -/
theorem MaxPt.exists_A {l : Idx m₁ m₂ m₃ → L} (hl : l ∈ KL T v) : ∃ A, RepL T v l A := by
  obtain ⟨A, hA, hA'⟩ := exists_rep (T := T) (v := v) (S3 T l) (fun p hp h hh => by
    have := M.HKE hh hl hp
    rw [S_swap23 l p h, S_swap12 l h p, this]; simp)
  exact ⟨A, fun p hp => ⟨hA p, fun q hq => hA' p hp q hq⟩⟩

omit M in
omit [Algebra ℂ L] [CharZero L] in
/-- self-adjointness -/
theorem RepL.selfAdj {l : Idx m₁ m₂ m₃ → L} {A : (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L)}
    (hA : RepL T v l A) {p q : Idx m₁ m₂ m₃ → L} (hp : p ∈ EL m₁ m₂ m₃ L) (hq : q ∈ EL m₁ m₂ m₃ L) :
    S3 T v (A p) q = S3 T v p (A q) := by
  rw [(hA p hp).2 q hq, S_swap23 v p (A q), (hA q hq).2 p hp, S_swap23 l p q]

/-- `ω(A_h p, A_l q) = ω(A_l p, A_h q)` -/
theorem MaxPt.symm_second {h l : Idx m₁ m₂ m₃ → L} (hh : h ∈ HL T v) (hl : l ∈ KL T v)
    {Ah Al : (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L)} (hAh : RepL T v h Ah)
    (hAl : RepL T v l Al) {p q : Idx m₁ m₂ m₃ → L} (hp : p ∈ EL m₁ m₂ m₃ L)
    (hq : q ∈ EL m₁ m₂ m₃ L) : S3 T v (Ah p) (Al q) = S3 T v (Al p) (Ah q) := by
  have key : ∀ w ∈ EL m₁ m₂ m₃ L, S3 T v (Ah w) (Al w) = 0 := by
    intro w hw
    have := (M.core hl hh hw).2 (-Ah w) (Submodule.neg_mem _ (hAh w hw).1) (-Al w)
      (Submodule.neg_mem _ (hAl w hw).1)
      (fun q hq => by rw [map_neg, LinearMap.neg_apply, (hAh w hw).2 q hq, S_swap12 w h q])
      (fun q hq => by rw [map_neg, LinearMap.neg_apply, (hAl w hw).2 q hq, S_swap12 w l q])
    simpa using this
  have h1 := key (p + q) (Submodule.add_mem _ hp hq)
  simp only [map_add, LinearMap.add_apply, key p hp, key q hq, zero_add, add_zero] at h1
  rw [S_swap23 v (Al p) (Ah q)]
  linear_combination h1

/-- (3) `[A_h, A_l] ≡ 0 mod H` -/
theorem MaxPt.comm {h l : Idx m₁ m₂ m₃ → L} (hh : h ∈ HL T v) (hl : l ∈ KL T v)
    {Ah Al : (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L)} (hAh : RepL T v h Ah)
    (hAl : RepL T v l Al) {p : Idx m₁ m₂ m₃ → L} (hp : p ∈ EL m₁ m₂ m₃ L) :
    Ah (Al p) - Al (Ah p) ∈ HL T v := by
  have hAlp := (hAl p hp).1
  have hAhp := (hAh p hp).1
  refine mem_HL.mpr ⟨Submodule.sub_mem _ (hAh _ hAlp).1 (hAl _ hAhp).1, fun q hq => ?_⟩
  rw [map_sub, LinearMap.sub_apply, hAh.selfAdj hAlp hq, hAl.selfAdj hAhp hq,
    M.symm_second hh hl hAh hAl hp hq, sub_self]

end MaxPt

/-- list part -/
def lp (i : Fin 3) (g : Idx m₁ m₂ m₃ → L) : Idx m₁ m₂ m₃ → L := fun a => if listOf a = i then g a else 0

omit [Algebra ℂ L] [Algebra ℝ L] [CharZero L] in
theorem lp_mem_onList (i : Fin 3) (g : Idx m₁ m₂ m₃ → L) : lp i g ∈ onList i :=
  fun a ha => by simp [lp, ha]

omit [Algebra ℂ L] [Algebra ℝ L] [CharZero L] in
theorem sum_lp (g : Idx m₁ m₂ m₃ → L) : g = lp 0 g + lp 1 g + lp 2 g := by
  funext a
  rcases a with a | a | a <;> simp [lp, listOf]

omit [Algebra ℂ L] [Algebra ℝ L] [CharZero L] in
theorem listSum_lp (i j : Fin 3) (g : Idx m₁ m₂ m₃ → L) :
    listSum j (lp i g) = if i = j then listSum i g else 0 := by
  change ∑ a ∈ Finset.univ.filter (fun a => listOf a = j), lp i g a = _
  split_ifs with h
  · subst h
    exact Finset.sum_congr rfl fun a ha => by simp [lp, (Finset.mem_filter.mp ha).2]
  · exact Finset.sum_eq_zero fun a ha => by
      have := (Finset.mem_filter.mp ha).2
      simp only [lp, this]; rw [ite_eq_right (Ne.symm h)]

omit [Algebra ℂ L] [Algebra ℝ L] [CharZero L] in
theorem lp_mem_E (i : Fin 3) {g : Idx m₁ m₂ m₃ → L} (hg : g ∈ EL m₁ m₂ m₃ L) :
    lp i g ∈ EL m₁ m₂ m₃ L := by
  simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker] at hg ⊢
  intro j
  rw [listSum_lp]; split_ifs
  · exact hg i
  · rfl

omit [Algebra ℂ L] [CharZero L] in
/-- (4) `S(v, P_i l, q) = S(l, P_i v, q)` -/
theorem S_lp (hv : v ∈ EL m₁ m₂ m₃ L) {l : Idx m₁ m₂ m₃ → L} (hl : l ∈ KL T v) (i : Fin 3)
    {q : Idx m₁ m₂ m₃ → L} (hq : q ∈ EL m₁ m₂ m₃ L) : S3 T v (lp i l) q = S3 T l (lp i v) q := by
  have _ := hv
  have same12 : ∀ (j : Fin 3) (a b c : Idx m₁ m₂ m₃ → L), S3 T (lp j a) (lp j b) c = 0 :=
    fun j a b c => tri_same_list _ (lp_mem_onList j a) (lp_mem_onList j b) c
  have same23 : ∀ (j : Fin 3) (a b c : Idx m₁ m₂ m₃ → L), S3 T c (lp j a) (lp j b) = 0 :=
    fun j a b c => by rw [S_swap12, S_swap23, same12]; simp
  have same13 : ∀ (j : Fin 3) (a b c : Idx m₁ m₂ m₃ → L), S3 T (lp j a) c (lp j b) = 0 :=
    fun j a b c => by rw [S_swap23, same12]; simp
  have hz : ∀ j, S3 T v l (lp j q) = 0 := fun j => hl _ (lp_mem_E j hq)
  have key : ∀ j, S3 T v (lp i l) (lp j q) = S3 T l (lp i v) (lp j q) := by
    intro j
    have h := hz j
    have e1 := sum_lp v
    have e2 := sum_lp l
    conv_lhs => rw [e1]
    conv_rhs => rw [e2]
    rw [e1, e2] at h
    simp only [map_add, LinearMap.add_apply] at h ⊢
    fin_cases i <;> fin_cases j <;>
      simp only [same12, same13, same23, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zero_add,
        add_zero, add_eq_zero_iff_eq_neg] at h ⊢
    all_goals
      try (rw [S_swap12 (lp _ l) (lp _ v)]; first | exact h | (rw [h, neg_neg]))
  rw [sum_lp q]
  simp only [map_add, key]

/-- (4) in the form `P_i l − A_l P_i v ∈ K` -/
theorem MaxPt.lp_sub_mem (M : MaxPt T v) {l : Idx m₁ m₂ m₃ → L} (hl : l ∈ KL T v)
    {A : (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L)} (hA : RepL T v l A) (i : Fin 3) :
    lp i l - A (lp i v) ∈ KL T v := by
  intro q hq
  rw [map_sub, LinearMap.sub_apply, S_lp M.mem hl i hq, (hA _ (lp_mem_E i M.mem)).2 q hq, sub_self]

end QA
