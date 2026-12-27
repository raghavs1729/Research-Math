import P.QA.BasisAt

/-!
# QA/BlockVals — the entries of `ι_x F̂` and `ι_y F̂` modulo `X³` on adapted vectors (`lem:w3-pole`)

`Φ` is a trilinear form over `O = L⟦X⟧` with `Φ(av p₁ q₁, av p₂ q₂, av p₃ q₃) ≡ ev3 (mod X³)` for `p_i ∈ E`
(`QA.Fhat_av`). At a point `v` of maximal rank, for `l ∈ K`, base `x = av v l` and directions `y = av p n`, the entries
needed in the block elimination are computed: the `A`-block (`A_WW` … `A_UU`), the radical rows (`g_WH` … `g_Uℓ`), the
residuals of the approximate solutions (`D_hW` … `D_ℓU`) and the second forms (`E_hh` … `E_ℓℓ`).
-/

open Matrix Circle PowerSeries

noncomputable section

namespace QA

variable {m₁ m₂ m₃ : ℕ} {L : Type} [Field L] [Algebra ℂ L] [Algebra ℝ L] [CharZero L] {T : Trio m₁ m₂ m₃}

variable (T) in
/-- the expansion modulo `X³` -/
def ev3 (p₁ q₁ p₂ q₂ p₃ q₃ : Idx m₁ m₂ m₃ → L) : L⟦X⟧ :=
  C (tri Jform q₁ q₂ q₃) + X * C (S3 T p₁ p₂ p₃) + X ^ 2 * C (S3 T q₁ p₂ p₃ + S3 T p₁ q₂ p₃ + S3 T p₁ p₂ q₃)

/-- congruence modulo `X^k` -/
def MX (k : ℕ) (a b : L⟦X⟧) : Prop := (X : L⟦X⟧) ^ k ∣ a - b

theorem MX.symm {k : ℕ} {a b : L⟦X⟧} (h : MX k a b) : MX k b a := by
  unfold MX at *; rw [← dvd_neg, neg_sub]; exact h

theorem MX.trans {k : ℕ} {a b c : L⟦X⟧} (h : MX k a b) (h' : MX k b c) : MX k a c := by
  unfold MX at *; rw [← sub_add_sub_cancel]; exact dvd_add h h'

theorem MX.add {k : ℕ} {a b a' b' : L⟦X⟧} (h : MX k a b) (h' : MX k a' b') : MX k (a + a') (b + b') := by
  unfold MX at *; rw [add_sub_add_comm]; exact dvd_add h h'

theorem MX.sub {k : ℕ} {a b a' b' : L⟦X⟧} (h : MX k a b) (h' : MX k a' b') : MX k (a - a') (b - b') := by
  unfold MX at *; rw [sub_sub_sub_comm]; exact dvd_sub h h'

theorem MX.neg {k : ℕ} {a b : L⟦X⟧} (h : MX k a b) : MX k (-a) (-b) := by
  unfold MX at *; rw [neg_sub_neg, ← neg_sub, dvd_neg]; exact h

theorem MX.mul_left {k : ℕ} (c : L⟦X⟧) {a b : L⟦X⟧} (h : MX k a b) : MX k (c * a) (c * b) := by
  unfold MX at *; rw [← mul_sub]; exact Dvd.dvd.mul_left h c

theorem MX.mul_X {k : ℕ} {a b : L⟦X⟧} (h : MX k a b) : MX (k + 1) (X * a) (X * b) := by
  unfold MX at *; rw [← mul_sub, pow_succ, mul_comm (X ^ k)]; exact mul_dvd_mul_left X h

theorem MX.mono {k k' : ℕ} (hk : k' ≤ k) {a b : L⟦X⟧} (h : MX k a b) : MX k' a b :=
  (pow_dvd_pow _ hk).trans h

theorem MX.refl (k : ℕ) (a : L⟦X⟧) : MX k a a := by unfold MX; simp

theorem MX.of_eq {k : ℕ} {a b : L⟦X⟧} (h : a = b) : MX k a b := h ▸ MX.refl k a

theorem MX_X_pow {k j : ℕ} (hj : k ≤ j) (a : L⟦X⟧) : MX k (X ^ j * a) 0 := by
  unfold MX; rw [sub_zero]; exact Dvd.dvd.mul_right (pow_dvd_pow _ hj) _

theorem MX_drop (a b : L⟦X⟧) : MX 3 (X * (X * a + X ^ 2 * b)) (X ^ 2 * a) := by
  unfold MX; rw [show X * (X * a + X ^ 2 * b) - X ^ 2 * a = X ^ 3 * b by ring]; exact dvd_mul_right _ _

theorem MX_drop' (b : L⟦X⟧) : MX 3 (X * (X ^ 2 * b)) 0 := by
  unfold MX; rw [show X * (X ^ 2 * b) - 0 = X ^ 3 * b by ring]; exact dvd_mul_right _ _

theorem av_zero (p : Idx m₁ m₂ m₃ → L) : av T p 0 = cv p := by
  funext i; simp [av, cv, mulVec_zero]

variable {Φ : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → L⟦X⟧}
  (hΦ : ∀ p₁ p₂ p₃ : Idx m₁ m₂ m₃ → L, p₁ ∈ EL m₁ m₂ m₃ L → p₂ ∈ EL m₁ m₂ m₃ L → p₃ ∈ EL m₁ m₂ m₃ L →
    ∀ q₁ q₂ q₃, MX 3 (tR Φ (av T p₁ q₁) (av T p₂ q₂) (av T p₃ q₃)) (ev3 T p₁ q₁ p₂ q₂ p₃ q₃))
include hΦ

/-- a general entry -/
theorem Fav {p₁ p₂ p₃ : Idx m₁ m₂ m₃ → L} (h₁ : p₁ ∈ EL m₁ m₂ m₃ L) (h₂ : p₂ ∈ EL m₁ m₂ m₃ L)
    (h₃ : p₃ ∈ EL m₁ m₂ m₃ L) (q₁ q₂ q₃ : Idx m₁ m₂ m₃ → L) {e : L⟦X⟧} (he : ev3 T p₁ q₁ p₂ q₂ p₃ q₃ = e) :
    MX 3 (tR Φ (av T p₁ q₁) (av T p₂ q₂) (av T p₃ q₃)) e := he ▸ hΦ _ _ _ h₁ h₂ h₃ q₁ q₂ q₃

theorem Fav_cv2 {p₁ p₂ p₃ : Idx m₁ m₂ m₃ → L} (h₁ : p₁ ∈ EL m₁ m₂ m₃ L) (h₂ : p₂ ∈ EL m₁ m₂ m₃ L)
    (h₃ : p₃ ∈ EL m₁ m₂ m₃ L) (q₁ q₃ : Idx m₁ m₂ m₃ → L) : MX 1 (tR Φ (av T p₁ q₁) (cv p₂) (av T p₃ q₃)) 0 := by
  rw [← av_zero]
  refine (hΦ _ _ _ h₁ h₂ h₃ q₁ 0 q₃).mono (by norm_num) |>.trans ?_
  unfold MX
  simp only [ev3, map_zero, LinearMap.zero_apply, map_add, sub_zero]
  rw [zero_add, pow_one]
  exact dvd_add (dvd_mul_right _ _) (Dvd.dvd.mul_right (dvd_pow_self _ two_ne_zero) _)

theorem Fav_cv3 {p₁ p₂ p₃ : Idx m₁ m₂ m₃ → L} (h₁ : p₁ ∈ EL m₁ m₂ m₃ L) (h₂ : p₂ ∈ EL m₁ m₂ m₃ L)
    (h₃ : p₃ ∈ EL m₁ m₂ m₃ L) (q₁ q₂ : Idx m₁ m₂ m₃ → L) : MX 1 (tR Φ (av T p₁ q₁) (av T p₂ q₂) (cv p₃)) 0 := by
  rw [← av_zero]
  refine (hΦ _ _ _ h₁ h₂ h₃ q₁ q₂ 0).mono (by norm_num) |>.trans ?_
  unfold MX
  simp only [ev3, map_zero, sub_zero]
  rw [zero_add, pow_one]
  exact dvd_add (dvd_mul_right _ _) (Dvd.dvd.mul_right (dvd_pow_self _ two_ne_zero) _)

section maxpt

variable {v l : Idx m₁ m₂ m₃ → L} (M : MaxPt T v) (hl : l ∈ KL T v)
include M hl

theorem S_v_E_K {e k : Idx m₁ m₂ m₃ → L} (he : e ∈ EL m₁ m₂ m₃ L) (hk : k ∈ KL T v) : S3 T v e k = 0 := by
  rw [S_swap23, hk e he, neg_zero]

/-! ### the `A`-block, `x = av v l` -/

theorem A_WW {w w' : Idx m₁ m₂ m₃ → L} (hw : w ∈ EL m₁ m₂ m₃ L) (hw' : w' ∈ EL m₁ m₂ m₃ L) :
    MX 3 (tR Φ (av T v l) (cv w) (cv w')) (X * C (S3 T v w w') + X ^ 2 * C (S3 T l w w')) := by
  rw [← av_zero (T := T) w, ← av_zero (T := T) w']
  exact Fav hΦ M.mem hw hw' l 0 0 (by simp [ev3])

theorem A_WU {w u : Idx m₁ m₂ m₃ → L} (hw : w ∈ EL m₁ m₂ m₃ L) (hu : u ∈ KL T v) :
    MX 3 (tR Φ (av T v l) (cv w) (av T 0 u)) 0 := by
  rw [← av_zero (T := T) w]
  exact Fav hΦ M.mem hw (Submodule.zero_mem _) l 0 u (by simp [ev3]; exact S_v_E_K hΦ M hl hw hu)

theorem A_UW {w u : Idx m₁ m₂ m₃ → L} (hw : w ∈ EL m₁ m₂ m₃ L) (hu : u ∈ KL T v) :
    MX 3 (tR Φ (av T v l) (av T 0 u) (cv w)) 0 := by
  rw [← av_zero (T := T) w]
  exact Fav hΦ M.mem (Submodule.zero_mem _) hw l u 0 (by simp [ev3, hu w hw])

theorem A_UU (u u' : Idx m₁ m₂ m₃ → L) :
    MX 3 (tR Φ (av T v l) (av T 0 u) (av T 0 u')) (C (tri Jform l u u')) :=
  Fav hΦ M.mem (Submodule.zero_mem _) (Submodule.zero_mem _) l u u' (by simp [ev3])

/-! ### the radical rows -/

theorem g_WH {w h : Idx m₁ m₂ m₃ → L} (hw : w ∈ EL m₁ m₂ m₃ L) (hh : h ∈ HL T v) :
    MX 3 (tR Φ (av T v l) (cv w) (cv h)) 0 := by
  rw [← av_zero (T := T) w, ← av_zero (T := T) h]
  refine Fav hΦ M.mem hw (HL_le_EL hh) l 0 0 ?_
  have h1 : S3 T v w h = 0 := by rw [S_swap23, M.rad_zero hh, neg_zero]
  have h2 : S3 T l w h = 0 := by rw [S_cyc, S_cyc, M.HKE hh hl hw]
  simp [ev3, h1, h2]

theorem g_Wl {w : Idx m₁ m₂ m₃ → L} (hw : w ∈ EL m₁ m₂ m₃ L) : MX 3 (tR Φ (av T v l) (cv w) (av T 0 l)) 0 := by
  rw [← av_zero (T := T) w]
  exact Fav hΦ M.mem hw (Submodule.zero_mem _) l 0 l (by simp [ev3]; exact S_v_E_K hΦ M hl hw hl)

theorem g_UH {u h : Idx m₁ m₂ m₃ → L} (hh : h ∈ HL T v) :
    MX 3 (tR Φ (av T v l) (av T 0 u) (cv h)) 0 := by
  rw [← av_zero (T := T) h]
  refine Fav hΦ M.mem (Submodule.zero_mem _) (HL_le_EL hh) l u 0 ?_
  have h1 : S3 T v u h = 0 := by rw [S_swap23, M.rad_zero hh, neg_zero]
  simp [ev3, h1]

theorem g_Ul (u : Idx m₁ m₂ m₃ → L) : MX 3 (tR Φ (av T v l) (av T 0 u) (av T 0 l)) 0 := by
  refine Fav hΦ M.mem (Submodule.zero_mem _) (Submodule.zero_mem _) l u l ?_
  have : tri (Jform : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → L) l u l = 0 := tri_self13 _ l u
  simp [ev3, this]

/-! ### residuals of the approximate solutions -/

theorem D_hW {q n' h' z w w₀ : Idx m₁ m₂ m₃ → L} (hq : q ∈ EL m₁ m₂ m₃ L) (hh' : h' ∈ HL T v)
    (hz : z ∈ EL m₁ m₂ m₃ L) (hw : w ∈ EL m₁ m₂ m₃ L) (hw₀ : w₀ ∈ EL m₁ m₂ m₃ L)
    (hzs : S3 T v w₀ z = S3 T q w₀ h') (hws : S3 T v w₀ w = S3 T n' w₀ h' - S3 T l w₀ z) :
    MX 3 (tR Φ (av T v l) (cv w₀) (cv z) + X * tR Φ (av T v l) (cv w₀) (cv w) - tR Φ (av T q n') (cv w₀) (cv h')) 0 := by
  have h1 := A_WW hΦ M hl hw₀ hz
  have h2 := ((A_WW hΦ M hl hw₀ hw).mul_X.mono (k' := 3) (by norm_num)).trans (MX_drop _ _)
  have h3 : MX 3 (tR Φ (av T q n') (cv w₀) (cv h')) (X * C (S3 T q w₀ h') + X ^ 2 * C (S3 T n' w₀ h')) := by
    rw [← av_zero (T := T) w₀, ← av_zero (T := T) h']
    exact Fav hΦ hq hw₀ (HL_le_EL hh') n' 0 0 (by simp [ev3])
  refine ((h1.add h2).sub h3).trans (MX.of_eq ?_)
  rw [hzs, hws, map_sub]; ring

theorem D_hU {q n' h' z w u : Idx m₁ m₂ m₃ → L} (hq : q ∈ EL m₁ m₂ m₃ L) (hh' : h' ∈ HL T v)
    (hz : z ∈ EL m₁ m₂ m₃ L) (hw : w ∈ EL m₁ m₂ m₃ L) (hu : u ∈ KL T v) :
    MX 3 (tR Φ (av T v l) (av T 0 u) (cv z) + X * tR Φ (av T v l) (av T 0 u) (cv w) -
      tR Φ (av T q n') (av T 0 u) (cv h')) 0 := by
  have h1 := A_UW hΦ M hl hz hu
  have h2 := ((A_UW hΦ M hl hw hu).mul_X.mono (k' := 3) (by norm_num)).trans (MX.of_eq (mul_zero X))
  have h3 : MX 3 (tR Φ (av T q n') (av T 0 u) (cv h')) 0 := by
    rw [← av_zero (T := T) h']
    refine Fav hΦ hq (Submodule.zero_mem _) (HL_le_EL hh') n' u 0 ?_
    have : S3 T q u h' = 0 := by rw [S_cyc, S_swap12, M.HKE hh' hu hq, neg_zero]
    simp [ev3, this]
  exact ((h1.add h2).sub h3).trans (MX.of_eq (by ring))

theorem D_lW {q n' zl w₀ : Idx m₁ m₂ m₃ → L} (hq : q ∈ EL m₁ m₂ m₃ L) (hzl : zl ∈ EL m₁ m₂ m₃ L)
    (hw₀ : w₀ ∈ EL m₁ m₂ m₃ L) (hzs : S3 T v w₀ zl = S3 T q w₀ l + S3 T v w₀ n') :
    MX 3 (tR Φ (av T v l) (cv w₀) (av T 0 (-n')) + X * tR Φ (av T v l) (cv w₀) (cv zl) -
      tR Φ (av T q n') (cv w₀) (av T 0 l)) 0 := by
  have h1 : MX 3 (tR Φ (av T v l) (cv w₀) (av T 0 (-n'))) (X ^ 2 * C (-S3 T v w₀ n')) := by
    rw [← av_zero (T := T) w₀]
    exact Fav hΦ M.mem hw₀ (Submodule.zero_mem _) l 0 (-n') (by simp [ev3])
  have h2 := ((A_WW hΦ M hl hw₀ hzl).mul_X.mono (k' := 3) (by norm_num)).trans (MX_drop _ _)
  have h3 : MX 3 (tR Φ (av T q n') (cv w₀) (av T 0 l)) (X ^ 2 * C (S3 T q w₀ l)) := by
    rw [← av_zero (T := T) w₀]
    exact Fav hΦ hq hw₀ (Submodule.zero_mem _) n' 0 l (by simp [ev3])
  refine ((h1.add h2).sub h3).trans (MX.of_eq ?_)
  rw [hzs, map_neg, map_add]; ring

theorem J_cyc (a b c : Idx m₁ m₂ m₃ → L) :
    tri (Jform : Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → Idx m₁ m₂ m₃ → L) a b c = -tri Jform c b a := by
  unfold Jform
  rw [tri_swap12, tri_swap23, tri_swap12]; ring

theorem D_lU {q n' zl u : Idx m₁ m₂ m₃ → L} (hq : q ∈ EL m₁ m₂ m₃ L) (hzl : zl ∈ EL m₁ m₂ m₃ L)
    (hu : u ∈ KL T v) :
    MX 3 (tR Φ (av T v l) (av T 0 u) (av T 0 (-n')) + X * tR Φ (av T v l) (av T 0 u) (cv zl) -
      tR Φ (av T q n') (av T 0 u) (av T 0 l)) 0 := by
  have h1 : MX 3 (tR Φ (av T v l) (av T 0 u) (av T 0 (-n'))) (C (-tri Jform l u n')) :=
    Fav hΦ M.mem (Submodule.zero_mem _) (Submodule.zero_mem _) l u (-n') (by simp [ev3])
  have h2 := ((A_UW hΦ M hl hzl hu).mul_X.mono (k' := 3) (by norm_num)).trans (MX.of_eq (mul_zero X))
  have h3 : MX 3 (tR Φ (av T q n') (av T 0 u) (av T 0 l)) (C (tri Jform n' u l)) :=
    Fav hΦ hq (Submodule.zero_mem _) (Submodule.zero_mem _) n' u l (by simp [ev3])
  refine ((h1.add h2).sub h3).trans (MX.of_eq ?_)
  rw [J_cyc hΦ M hl n' u l, map_neg]; ring

/-! ### the second forms -/

theorem E_hh {p n h z w : Idx m₁ m₂ m₃ → L} (hp : p ∈ EL m₁ m₂ m₃ L) (hh : h ∈ HL T v) (hz : z ∈ EL m₁ m₂ m₃ L)
    (hw : w ∈ EL m₁ m₂ m₃ L) :
    MX 3 (tR Φ (av T p n) (cv h) (cv z) + X * tR Φ (av T p n) (cv h) (cv w))
      (X * C (S3 T p h z) + X ^ 2 * C (S3 T n h z + S3 T p h w)) := by
  have h1 : MX 3 (tR Φ (av T p n) (cv h) (cv z)) (X * C (S3 T p h z) + X ^ 2 * C (S3 T n h z)) := by
    rw [← av_zero (T := T) h, ← av_zero (T := T) z]
    exact Fav hΦ hp (HL_le_EL hh) hz n 0 0 (by simp [ev3])
  have h2 : MX 3 (X * tR Φ (av T p n) (cv h) (cv w)) (X ^ 2 * C (S3 T p h w)) := by
    have h4 : MX 3 (tR Φ (av T p n) (cv h) (cv w)) (X * C (S3 T p h w) + X ^ 2 * C (S3 T n h w)) := by
      rw [← av_zero (T := T) h, ← av_zero (T := T) w]
      exact Fav hΦ hp (HL_le_EL hh) hw n 0 0 (by simp [ev3])
    exact (h4.mul_X.mono (k' := 3) (by norm_num)).trans (MX_drop _ _)
  exact (h1.add h2).trans (MX.of_eq (by rw [map_add]; ring))

theorem E_hl {p n n' h zl : Idx m₁ m₂ m₃ → L} (hp : p ∈ EL m₁ m₂ m₃ L) (hh : h ∈ HL T v)
    (hzl : zl ∈ EL m₁ m₂ m₃ L) :
    MX 3 (tR Φ (av T p n) (cv h) (av T 0 (-n')) + X * tR Φ (av T p n) (cv h) (cv zl))
      (X ^ 2 * C (S3 T p h zl - S3 T p h n')) := by
  have h1 : MX 3 (tR Φ (av T p n) (cv h) (av T 0 (-n'))) (X ^ 2 * C (-S3 T p h n')) := by
    rw [← av_zero (T := T) h]
    exact Fav hΦ hp (HL_le_EL hh) (Submodule.zero_mem _) n 0 (-n') (by simp [ev3])
  have h2 : MX 3 (X * tR Φ (av T p n) (cv h) (cv zl)) (X ^ 2 * C (S3 T p h zl)) := by
    have h4 : MX 3 (tR Φ (av T p n) (cv h) (cv zl)) (X * C (S3 T p h zl) + X ^ 2 * C (S3 T n h zl)) := by
      rw [← av_zero (T := T) h, ← av_zero (T := T) zl]
      exact Fav hΦ hp (HL_le_EL hh) hzl n 0 0 (by simp [ev3])
    exact (h4.mul_X.mono (k' := 3) (by norm_num)).trans (MX_drop _ _)
  exact (h1.add h2).trans (MX.of_eq (by rw [map_sub, map_neg]; ring))

theorem E_lh {p n z w : Idx m₁ m₂ m₃ → L} (hp : p ∈ EL m₁ m₂ m₃ L) (hz : z ∈ EL m₁ m₂ m₃ L)
    (hw : w ∈ EL m₁ m₂ m₃ L) :
    MX 3 (tR Φ (av T p n) (av T 0 l) (cv z) + X * tR Φ (av T p n) (av T 0 l) (cv w)) (X ^ 2 * C (S3 T p l z)) := by
  have h1 : MX 3 (tR Φ (av T p n) (av T 0 l) (cv z)) (X ^ 2 * C (S3 T p l z)) := by
    rw [← av_zero (T := T) z]
    exact Fav hΦ hp (Submodule.zero_mem _) hz n l 0 (by simp [ev3])
  have h2 : MX 3 (X * tR Φ (av T p n) (av T 0 l) (cv w)) 0 := by
    have h4 : MX 3 (tR Φ (av T p n) (av T 0 l) (cv w)) (X ^ 2 * C (S3 T p l w)) := by
      rw [← av_zero (T := T) w]
      exact Fav hΦ hp (Submodule.zero_mem _) hw n l 0 (by simp [ev3])
    exact (h4.mul_X.mono (k' := 3) (by norm_num)).trans (MX_drop' _)
  exact (h1.add h2).trans (MX.of_eq (by ring))

theorem E_ll {p n n' zl : Idx m₁ m₂ m₃ → L} (hp : p ∈ EL m₁ m₂ m₃ L) (hzl : zl ∈ EL m₁ m₂ m₃ L) :
    MX 3 (tR Φ (av T p n) (av T 0 l) (av T 0 (-n')) + X * tR Φ (av T p n) (av T 0 l) (cv zl))
      (C (-tri Jform n l n')) := by
  have h1 : MX 3 (tR Φ (av T p n) (av T 0 l) (av T 0 (-n'))) (C (-tri Jform n l n')) :=
    Fav hΦ hp (Submodule.zero_mem _) (Submodule.zero_mem _) n l (-n') (by simp [ev3])
  have h2 : MX 3 (X * tR Φ (av T p n) (av T 0 l) (cv zl)) 0 := by
    have h4 : MX 3 (tR Φ (av T p n) (av T 0 l) (cv zl)) (X ^ 2 * C (S3 T p l zl)) := by
      rw [← av_zero (T := T) zl]
      exact Fav hΦ hp (Submodule.zero_mem _) hzl n l 0 (by simp [ev3])
    exact (h4.mul_X.mono (k' := 3) (by norm_num)).trans (MX_drop' _)
  exact (h1.add h2).trans (MX.of_eq (by ring))

end maxpt

end QA
