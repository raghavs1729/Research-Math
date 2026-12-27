import P.QA.Rotate
import P.QA.WeightC

/-!
# QA/TorusG — torus elements of the monodromy closure (`thm:w3-blocks` (a) for `h_θ`; `lem:w3-weights`)

`exists_torus`: under `ListsOK`, the lists form blocks (`Fuchs.Torus`: `rep j` the block of list `j`, equal counts in a
block) such that for every block `b` and every `θ` the element acting by `h_θ = e^{−iθ}(1 + (e^{imθ} − 1) w w*)` on the
lists of `b` and trivially on the others lies in `G`; and either some block is a single list, or the three lists
form one block and are pairwise twins (`QA.Twin`).
-/

open Matrix Circle CirclePlan.Poly Fuchs

namespace QA

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

theorem hθ_conj {P : Matrix (Fin m) (Fin m) ℂ} (hP : Pᴴ * P = 1) (θ : ℝ) (w : Fin m → ℂ) :
    P * hθ m θ w * Pᴴ = hθ m θ (P *ᵥ w) := by
  have hP' : P * Pᴴ = 1 := mul_eq_one_comm.mp hP
  simp only [hθ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hP',
    mul_outer, outer_mul, conjTranspose_conjTranspose]

theorem exists_X (hm : 0 < m) {w : Fin m → ℂ} (hw : star w ⬝ᵥ w = 1) (θ : ℝ) :
    ∃ X : suLie m, NormedSpace.exp (X : Matrix (Fin m) (Fin m) ℂ) = hθ m θ w := by
  obtain ⟨X, hX1, hX2, hX⟩ := suExp (Fin m) _ (hθ_mem hw θ)
  exact ⟨⟨X, hX1, hX2⟩, hX⟩

theorem exp_zero_su : NormedSpace.exp ((0 : suLie m) : Matrix (Fin m) (Fin m) ℂ) = 1 := by
  show NormedSpace.exp (0 : Matrix (Fin m) (Fin m) ℂ) = 1
  exact NormedSpace.exp_zero

theorem mem_of_lieH {x : suLie m₁} {y : suLie m₂} {z : suLie m₃} (h : (x, (y, z)) ∈ lieH T)
    {A : Matrix (Fin m₁) (Fin m₁) ℂ} {B : Matrix (Fin m₂) (Fin m₂) ℂ} {C : Matrix (Fin m₃) (Fin m₃) ℂ}
    (hA : NormedSpace.exp (x : Matrix (Fin m₁) (Fin m₁) ℂ) = A)
    (hB : NormedSpace.exp (y : Matrix (Fin m₂) (Fin m₂) ℂ) = B)
    (hC : NormedSpace.exp (z : Matrix (Fin m₃) (Fin m₃) ℂ) = C) : blk3 A B C ∈ closureUV (gU T) (gV T) := by
  rw [← hA, ← hB, ← hC]; exact exp_lieH h

theorem blk3_one_mem : blk3 (1 : Matrix (Fin m₁) (Fin m₁) ℂ) (1 : Matrix (Fin m₂) (Fin m₂) ℂ)
    (1 : Matrix (Fin m₃) (Fin m₃) ℂ) ∈ closureUV (gU T) (gV T) := by
  rw [blk3_one]; exact one_mem_closureUV _ _

theorem fin3_cases (b : Fin 3) : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp

theorem gTor_eq (rep : Fin 3 → Fin 3) (b : Fin 3) (θ : ℝ) {A : Matrix (Fin m₁) (Fin m₁) ℂ}
    {B : Matrix (Fin m₂) (Fin m₂) ℂ} {C : Matrix (Fin m₃) (Fin m₃) ℂ}
    (hA : (if rep 0 = b then hθ m₁ θ (wA T) else 1) = A) (hB : (if rep 1 = b then hθ m₂ θ (wB T) else 1) = B)
    (hC : (if rep 2 = b then hθ m₃ θ (wC T) else 1) = C) : gTor T rep b θ = blk3 A B C := by
  rw [gTor, hA, hB, hC]

section free

variable (h : ListsOK T)
include h

theorem torus_free (hall : ∀ x y z, (x, (y, z)) ∈ lieH T) :
    ∃ tor : Torus T, (∃ b, nb tor.rep b = 1) ∨ (Twin T.A T.B ∧ Twin T.A T.C) := by
  obtain ⟨c₁, c₂, c₃⟩ := h.counts
  refine ⟨⟨id, fun j => rfl, fun b θ => ?_⟩, Or.inl ⟨0, by simp [nb]⟩⟩
  obtain ⟨X, hX⟩ := exists_X (by omega : 0 < m₁) (star_sv_dot T.A (by omega)) θ
  obtain ⟨Y, hY⟩ := exists_X (by omega : 0 < m₂) (star_sv_dot T.B (by omega)) θ
  obtain ⟨Z, hZ⟩ := exists_X (by omega : 0 < m₃) (star_sv_dot T.C (by omega)) θ
  rcases fin3_cases b with rfl | rfl | rfl
  · rw [gTor_eq (T := T) (id) 0 θ (if_pos rfl) (if_neg (by decide)) (if_neg (by decide))]
    exact mem_of_lieH (hall X 0 0) hX exp_zero_su exp_zero_su
  · rw [gTor_eq (T := T) (id) 1 θ (if_neg (by decide)) (if_pos rfl) (if_neg (by decide))]
    exact mem_of_lieH (hall 0 Y 0) exp_zero_su hY exp_zero_su
  · rw [gTor_eq (T := T) (id) 2 θ (if_neg (by decide)) (if_neg (by decide)) (if_pos rfl)]
    exact mem_of_lieH (hall 0 0 Z) exp_zero_su exp_zero_su hZ

end free

theorem torus_12 {T : Trio m₁ m₁ m₃} (h : ListsOK T) {P : Matrix (Fin m₁) (Fin m₁) ℂ} (hP : Pᴴ * P = 1)
    (hPw : P *ᵥ wA T = wB T)
    (hiff : ∀ x y z, (x, (y, z)) ∈ lieH T ↔ (y : Matrix (Fin m₁) (Fin m₁) ℂ) = P * x * Pᴴ) :
    ∃ tor : Torus T, (∃ b, nb tor.rep b = 1) ∨ (Twin T.A T.B ∧ Twin T.A T.C) := by
  obtain ⟨c₁, c₂, c₃⟩ := h.counts
  refine ⟨⟨![0, 0, 2], fun j => by fin_cases j <;> rfl, fun b θ => ?_⟩, Or.inl ⟨2, by simp [nb]⟩⟩
  obtain ⟨X, hX⟩ := exists_X (by omega : 0 < m₁) (star_sv_dot T.A (by omega)) θ
  obtain ⟨Z, hZ⟩ := exists_X (by omega : 0 < m₃) (star_sv_dot T.C (by omega)) θ
  rcases fin3_cases b with rfl | rfl | rfl
  · rw [gTor_eq (T := T) (![0, 0, 2]) 0 θ (if_pos rfl) (if_pos rfl) (if_neg (by decide))]
    have hYc : ((⟨P * X * Pᴴ, conj_mem_su hP X.2⟩ : suLie m₁) : Matrix (Fin m₁) (Fin m₁) ℂ) =
        P * X * Pᴴ := rfl
    have hYe : NormedSpace.exp ((⟨P * X * Pᴴ, conj_mem_su hP X.2⟩ : suLie m₁) : Matrix (Fin m₁) (Fin m₁) ℂ) =
        hθ m₁ θ (wB T) := by rw [hYc, exp_conj_unitary hP, hX, hθ_conj hP, hPw]
    exact mem_of_lieH ((hiff X _ 0).mpr hYc) hX hYe exp_zero_su
  · rw [gTor_eq (T := T) (![0, 0, 2]) 1 θ (if_neg (by decide)) (if_neg (by decide)) (if_neg (by decide))]
    exact blk3_one_mem
  · rw [gTor_eq (T := T) (![0, 0, 2]) 2 θ (if_neg (by decide)) (if_neg (by decide)) (if_pos rfl)]
    exact mem_of_lieH ((hiff 0 0 Z).mpr (by simp)) exp_zero_su exp_zero_su hZ

theorem torus_13 {T : Trio m₁ m₂ m₁} (h : ListsOK T) {P : Matrix (Fin m₁) (Fin m₁) ℂ} (hP : Pᴴ * P = 1)
    (hPw : P *ᵥ wA T = wC T)
    (hiff : ∀ x y z, (x, (y, z)) ∈ lieH T ↔ (z : Matrix (Fin m₁) (Fin m₁) ℂ) = P * x * Pᴴ) :
    ∃ tor : Torus T, (∃ b, nb tor.rep b = 1) ∨ (Twin T.A T.B ∧ Twin T.A T.C) := by
  obtain ⟨c₁, c₂, c₃⟩ := h.counts
  refine ⟨⟨![0, 1, 0], fun j => by fin_cases j <;> rfl, fun b θ => ?_⟩, Or.inl ⟨1, by simp [nb]⟩⟩
  obtain ⟨X, hX⟩ := exists_X (by omega : 0 < m₁) (star_sv_dot T.A (by omega)) θ
  obtain ⟨Y, hY⟩ := exists_X (by omega : 0 < m₂) (star_sv_dot T.B (by omega)) θ
  rcases fin3_cases b with rfl | rfl | rfl
  · rw [gTor_eq (T := T) (![0, 1, 0]) 0 θ (if_pos rfl) (if_neg (by decide)) (if_pos rfl)]
    have hYc : ((⟨P * X * Pᴴ, conj_mem_su hP X.2⟩ : suLie m₁) : Matrix (Fin m₁) (Fin m₁) ℂ) =
        P * X * Pᴴ := rfl
    have hYe : NormedSpace.exp ((⟨P * X * Pᴴ, conj_mem_su hP X.2⟩ : suLie m₁) : Matrix (Fin m₁) (Fin m₁) ℂ) =
        hθ m₁ θ (wC T) := by rw [hYc, exp_conj_unitary hP, hX, hθ_conj hP, hPw]
    exact mem_of_lieH ((hiff X 0 _).mpr hYc) hX exp_zero_su hYe
  · rw [gTor_eq (T := T) (![0, 1, 0]) 1 θ (if_neg (by decide)) (if_pos rfl) (if_neg (by decide))]
    exact mem_of_lieH ((hiff 0 Y 0).mpr (by simp)) exp_zero_su hY exp_zero_su
  · rw [gTor_eq (T := T) (![0, 1, 0]) 2 θ (if_neg (by decide)) (if_neg (by decide)) (if_neg (by decide))]
    exact blk3_one_mem

theorem torus_23 {T : Trio m₁ m₂ m₂} (h : ListsOK T) {P : Matrix (Fin m₂) (Fin m₂) ℂ} (hP : Pᴴ * P = 1)
    (hPw : P *ᵥ wB T = wC T)
    (hiff : ∀ x y z, (x, (y, z)) ∈ lieH T ↔ (z : Matrix (Fin m₂) (Fin m₂) ℂ) = P * y * Pᴴ) :
    ∃ tor : Torus T, (∃ b, nb tor.rep b = 1) ∨ (Twin T.A T.B ∧ Twin T.A T.C) := by
  obtain ⟨c₁, c₂, c₃⟩ := h.counts
  refine ⟨⟨![0, 1, 1], fun j => by fin_cases j <;> rfl, fun b θ => ?_⟩, Or.inl ⟨0, by simp [nb]⟩⟩
  obtain ⟨X, hX⟩ := exists_X (by omega : 0 < m₁) (star_sv_dot T.A (by omega)) θ
  obtain ⟨Y, hY⟩ := exists_X (by omega : 0 < m₂) (star_sv_dot T.B (by omega)) θ
  rcases fin3_cases b with rfl | rfl | rfl
  · rw [gTor_eq (T := T) (![0, 1, 1]) 0 θ (if_pos rfl) (if_neg (by decide)) (if_neg (by decide))]
    exact mem_of_lieH ((hiff X 0 0).mpr (by simp)) hX exp_zero_su exp_zero_su
  · rw [gTor_eq (T := T) (![0, 1, 1]) 1 θ (if_neg (by decide)) (if_pos rfl) (if_pos rfl)]
    have hYc : ((⟨P * Y * Pᴴ, conj_mem_su hP Y.2⟩ : suLie m₂) : Matrix (Fin m₂) (Fin m₂) ℂ) =
        P * Y * Pᴴ := rfl
    have hYe : NormedSpace.exp ((⟨P * Y * Pᴴ, conj_mem_su hP Y.2⟩ : suLie m₂) : Matrix (Fin m₂) (Fin m₂) ℂ) =
        hθ m₂ θ (wC T) := by rw [hYc, exp_conj_unitary hP, hY, hθ_conj hP, hPw]
    exact mem_of_lieH ((hiff 0 Y _).mpr hYc) exp_zero_su hY hYe
  · rw [gTor_eq (T := T) (![0, 1, 1]) 2 θ (if_neg (by decide)) (if_neg (by decide)) (if_neg (by decide))]
    exact blk3_one_mem

theorem torus_123 {T : Trio m₁ m₁ m₁} (h : ListsOK T) {P Q : Matrix (Fin m₁) (Fin m₁) ℂ} (hP : Pᴴ * P = 1)
    (hPw : P *ᵥ wA T = wB T) (hQ : Qᴴ * Q = 1) (hQw : Q *ᵥ wA T = wC T)
    (hiff : ∀ x y z, (x, (y, z)) ∈ lieH T ↔ ((y : Matrix (Fin m₁) (Fin m₁) ℂ) = P * x * Pᴴ ∧
      (z : Matrix (Fin m₁) (Fin m₁) ℂ) = Q * x * Qᴴ)) :
    ∃ tor : Torus T, (∃ b, nb tor.rep b = 1) ∨ (Twin T.A T.B ∧ Twin T.A T.C) := by
  obtain ⟨c₁, c₂, c₃⟩ := h.counts
  obtain ⟨o1, -, -⟩ := lieH_onto h
  refine ⟨⟨![0, 0, 0], fun j => by fin_cases j <;> rfl, fun b θ => ?_⟩, Or.inr ?_⟩
  · obtain ⟨X, hX⟩ := exists_X (by omega : 0 < m₁) (star_sv_dot T.A (by omega)) θ
    rcases fin3_cases b with rfl | rfl | rfl
    · rw [gTor_eq (T := T) (![0, 0, 0]) 0 θ (if_pos rfl) (if_pos rfl) (if_pos rfl)]
      have hYc : ((⟨P * X * Pᴴ, conj_mem_su hP X.2⟩ : suLie m₁) : Matrix (Fin m₁) (Fin m₁) ℂ) =
          P * X * Pᴴ := rfl
      have hYe : NormedSpace.exp ((⟨P * X * Pᴴ, conj_mem_su hP X.2⟩ : suLie m₁) : Matrix (Fin m₁) (Fin m₁) ℂ) =
          hθ m₁ θ (wB T) := by rw [hYc, exp_conj_unitary hP, hX, hθ_conj hP, hPw]
      have hZc : ((⟨Q * X * Qᴴ, conj_mem_su hQ X.2⟩ : suLie m₁) : Matrix (Fin m₁) (Fin m₁) ℂ) =
          Q * X * Qᴴ := rfl
      have hZe : NormedSpace.exp ((⟨Q * X * Qᴴ, conj_mem_su hQ X.2⟩ : suLie m₁) : Matrix (Fin m₁) (Fin m₁) ℂ) =
          hθ m₁ θ (wC T) := by rw [hZc, exp_conj_unitary hQ, hX, hθ_conj hQ, hQw]
      exact mem_of_lieH ((hiff X _ _).mpr ⟨hYc, hZc⟩) hX hYe hZe
    · rw [gTor_eq (T := T) (![0, 0, 0]) 1 θ (if_neg (by decide)) (if_neg (by decide)) (if_neg (by decide))]
      exact blk3_one_mem
    · rw [gTor_eq (T := T) (![0, 0, 0]) 2 θ (if_neg (by decide)) (if_neg (by decide)) (if_neg (by decide))]
      exact blk3_one_mem
  · have rel : ∀ gA gB gC : Matrix (Fin m₁) (Fin m₁) ℂ, blk3 gA gB gC ∈ closureUV (gU T) (gV T) →
        gAᴴ * gA = 1 → gBᴴ * gB = 1 → gCᴴ * gC = 1 → ∀ A ∈ suSet m₁,
        gB * (P * A * Pᴴ) * gBᴴ = P * (gA * A * gAᴴ) * Pᴴ ∧
        gC * (Q * A * Qᴴ) * gCᴴ = Q * (gA * A * gAᴴ) * Qᴴ := by
      intro gA gB gC hg hA hB hC A hAs
      obtain ⟨Y, Z, hYZ⟩ := o1 ⟨A, hAs⟩
      obtain ⟨hY, hZ⟩ := (hiff _ _ _).mp hYZ
      have h5 := (hiff _ _ _).mp (lieH_conj hg (mul_eq_one_comm.mp hA) (mul_eq_one_comm.mp hB)
        (mul_eq_one_comm.mp hC) hYZ (x' := ⟨_, conj_mem_su hA hAs⟩) (y' := ⟨_, conj_mem_su hB Y.2⟩)
        (z' := ⟨_, conj_mem_su hC Z.2⟩) rfl rfl rfl)
      have h6 := h5.1
      have h7 := h5.2
      dsimp only at h6 h7
      rw [hY] at h6
      rw [hZ] at h7
      exact ⟨h6, h7⟩
    have uD : ∀ Z : ArcList m₁, (Dm Z.b)ᴴ * Dm Z.b = 1 := fun Z =>
      mem_unitaryGroup_iff'.mp (diagonal_mem_unitaryGroup Z.b)
    have uV : ∀ Z : ArcList m₁, (Dm Z.b * Rm Z.b Z.e)ᴴ * (Dm Z.b * Rm Z.b Z.e) = 1 := fun Z =>
      mem_unitaryGroup_iff'.mp (model_mem_unitaryGroup (interlacing_of Z))
    have rU := rel _ _ _ jU_memG (uD T.A) (uD T.B) (uD T.C)
    have hVG : blk3 (Dm T.A.b * Rm T.A.b T.A.e) (Dm T.B.b * Rm T.B.b T.B.e) (Dm T.C.b * Rm T.C.b T.C.e) ∈
        closureUV (gU T) (gV T) := by rw [← blk3_mul]; exact jV_memG
    have rV := rel _ _ _ hVG (uV T.A) (uV T.B) (uV T.C)
    exact ⟨⟨P, hP, fun A hA => (rU A hA).1, fun A hA => (rV A hA).1⟩,
      ⟨Q, hQ, fun A hA => (rU A hA).2, fun A hA => (rV A hA).2⟩⟩

/-- **the torus** -/
theorem exists_torus (h : ListsOK T) :
    ∃ tor : Torus T, (∃ b, nb tor.rep b = 1) ∨ (Twin T.A T.B ∧ Twin T.A T.C) := by
  obtain ⟨c₁, c₂, c₃⟩ := h.counts
  have hw₁ := star_sv_dot T.A (by omega)
  have hw₂ := star_sv_dot T.B (by omega)
  have hw₃ := star_sv_dot T.C (by omega)
  obtain ⟨o1, o2, o3⟩ := lieH_onto h
  have hstab : ∀ a b c, (a, (b, c)) ∈ lieH T → (AdR hw₁ a, (AdR hw₂ b, AdR hw₃ c)) ∈ lieH T := by
    intro a b c habc
    refine lieH_conj (gA := Rf _) (gB := Rf _) (gC := Rf _) (gA' := Rfi _) (gB' := Rfi _) (gC' := Rfi _) ?_
      (Rf_mul_Rfi_sv _ h.mA) (Rf_mul_Rfi_sv _ h.mB) (Rf_mul_Rfi_sv _ h.mC) habc rfl rfl rfl
    rw [Rf_sv _ h.mA, Rf_sv _ h.mB, Rf_sv _ h.mC]; exact jR_memG
  rcases blocks_algebra (by omega) (by omega) (by omega) hw₁ hw₂ hw₃ (lieH T) o1 o2 o3 hstab with
    hall | ⟨rfl, P, hP, hPw, hiff⟩ | ⟨rfl, P, hP, hPw, hiff⟩ | ⟨rfl, P, hP, hPw, hiff⟩ |
      ⟨rfl, rfl, P, Q, hP, hPw, hQ, hQw, hiff⟩
  · exact torus_free h hall
  · exact torus_12 h hP hPw hiff
  · exact torus_13 h hP hPw hiff
  · exact torus_23 h hP hPw hiff
  · exact torus_123 h hP hPw hQ hQw hiff

end QA
