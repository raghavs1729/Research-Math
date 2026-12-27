import P.QA.BlockGroup
import P.QA.BlocksAlg
import P.QA.Blocks
import P.QA.Transitive

/-!
# QA/Rotate — simultaneous rotations (`thm:w3-blocks`, `cor:w3-rotate`; w3-mono.tex l.252–330)

**Statement** (`rotate`). For three lists of mass `1/4` with at least three arcs each whose one-list closures contain
`SU(m_i)`, and which are not three twins (`Twin`) when all counts are three, every vector `x` of `ℂ^{m₁} ⊕ ℂ^{m₂} ⊕ ℂ^{m₃}` is moved by some
`g` in the joint monodromy closure `G` to a vector whose `i`th component is orthogonal to `s_i`, `i = 1, 2, 3`.

Proof: `QA.blocks_algebra` applied to `𝔥` (`QA.lieH`) gives the blocks. In a block with fewer lists than its count
there is a unit vector orthogonal to the vectors to be moved (`exists_rot`). A block of three lists of count three
would make them twins, that is mutual translates (`QA.translate_of_twin`).
-/

open Matrix Circle CirclePlan.Poly Fuchs Pointwise

namespace QA

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m m₁ m₂ m₃ : ℕ}

theorem exists_rot (hm : 2 ≤ m) {ι : Type*} [Fintype ι] (hcard : Fintype.card ι < m) (v : ι → Fin m → ℂ)
    {w : Fin m → ℂ} (hw : star w ⬝ᵥ w = 1) :
    ∃ h ∈ specialUnitaryGroup (Fin m) ℂ, ∀ j, star w ⬝ᵥ (h *ᵥ v j) = 0 := by
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).mp
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (Matrix.of v).mulVecLin) (by simpa using hcard))
  have hu' : ∀ j, v j ⬝ᵥ u = 0 := fun j => congrFun (LinearMap.mem_ker.mp hu) j
  set y : Fin m → ℂ := star (nrm u)
  have hy : star y ⬝ᵥ y = 1 := by
    have h1 := sum_norm_sq_eq (nrm u)
    rw [show ∑ i, ‖nrm u i‖ ^ 2 = 1 from nrm_mem_usph hu0] at h1
    rw [star_star, dotProduct_comm, ← h1, Complex.ofReal_one]
  obtain ⟨h, hh, hhy⟩ := su_transitive_matrix hm hy hw
  refine ⟨h, hh, fun j => ?_⟩
  have hU := mem_unitaryGroup_iff'.mp (mem_specialUnitaryGroup_iff.mp hh).1
  rw [← hhy, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose, hU, one_mulVec,
    star_star, nrm, smul_dotProduct, dotProduct_comm, hu' j, smul_zero]

/-- transport of the orthogonality by a unitary identification -/
theorem rot_conj {P h : Matrix (Fin m) (Fin m) ℂ} (hP : Pᴴ * P = 1) {w w' v : Fin m → ℂ} (hw : P *ᵥ w = w')
    (hv : star w ⬝ᵥ (h *ᵥ (Pᴴ *ᵥ v)) = 0) : star w' ⬝ᵥ ((P * h * Pᴴ) *ᵥ v) = 0 := by
  rw [← hw, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP,
    Matrix.one_mul, ← mulVec_mulVec]
  exact hv

theorem exp_conj_unitary {P : Matrix (Fin m) (Fin m) ℂ} (hP : Pᴴ * P = 1) (X : Matrix (Fin m) (Fin m) ℂ) :
    NormedSpace.exp (P * X * Pᴴ) = P * NormedSpace.exp X * Pᴴ :=
  Matrix.exp_units_conj ⟨P, Pᴴ, mul_eq_one_comm.mp hP, hP⟩ X

theorem Rf_sv (X : ArcList m) (h : X.mass = 1 / 4) : Rf (sv X.b X.e) = Rm X.b X.e := by
  rw [Rm_eq_refl h]; rfl

theorem Rf_mul_Rfi_sv (X : ArcList m) (h : X.mass = 1 / 4) : Rf (sv X.b X.e) * Rfi (sv X.b X.e) = 1 := by
  have h1 : Rfi (sv X.b X.e) = star (Rf (sv X.b X.e)) := by
    rw [← conjTranspose_Rfi, star_eq_conjTranspose, conjTranspose_conjTranspose]
  rw [h1, Rf_sv X h]
  exact mem_unitaryGroup_iff.mp (Rm_mem_unitaryGroup (interlacing_of X))

theorem conj_mem_su {g X : Matrix (Fin m) (Fin m) ℂ} (hg : gᴴ * g = 1) (hX : X ∈ suSet m) :
    g * X * gᴴ ∈ suSet m := by
  refine ⟨?_, ?_⟩
  · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hX.1]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · rw [trace_mul_comm, ← Matrix.mul_assoc, hg, Matrix.one_mul]; exact hX.2

theorem star_sv_dot (X : ArcList m) (hm : 0 < m) : star (sv X.b X.e) ⬝ᵥ sv X.b X.e = 1 :=
  star_dotProduct_self _ (sum_norm_sv (interlacing_of X) hm)

variable {T : Trio m₁ m₂ m₃}

theorem jU_memG : jU T ∈ closureUV (gU T) (gV T) := subset_closure (Submonoid.subset_closure (Or.inl rfl))
theorem jV_memG : jU T * jR T ∈ closureUV (gU T) (gV T) :=
  subset_closure (Submonoid.subset_closure (Or.inr rfl))

theorem jR_memG : jR T ∈ closureUV (gU T) (gV T) := by
  have e1 : jU T * star (jU T) = 1 := mem_unitaryGroup_iff.mp (jU_mem T)
  have e2 : star (jU T) * jU T = 1 := mem_unitaryGroup_iff'.mp (jU_mem T)
  have h := mul_mem_closureUV _ _ _ (inv_mem_closureUV _ _ ⟨_, _, e1, e2⟩ jU_memG) _ (jV_memG (T := T))
  have e3 : star (jU T) * (jU T * jR T) = jR T := by rw [← Matrix.mul_assoc, e2, Matrix.one_mul]
  rw [← e3]; exact h

/-- the rotated vector, read list by list -/
def RotOK (T : Trio m₁ m₂ m₃) (x : Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∃ g ∈ closureUV (gU T) (gV T),
      sv T.A.b T.A.e ⬝ᵥ (fun i => (g *ᵥ x) (Sum.inl i)) = 0 ∧
      sv T.B.b T.B.e ⬝ᵥ (fun i => (g *ᵥ x) (Sum.inr (Sum.inl i))) = 0 ∧
      sv T.C.b T.C.e ⬝ᵥ (fun i => (g *ᵥ x) (Sum.inr (Sum.inr i))) = 0

theorem rotOK_of {x : Idx m₁ m₂ m₃ → ℂ} {gA : Matrix (Fin m₁) (Fin m₁) ℂ} {gB : Matrix (Fin m₂) (Fin m₂) ℂ}
    {gC : Matrix (Fin m₃) (Fin m₃) ℂ} (hg : blk3 gA gB gC ∈ closureUV (gU T) (gV T))
    (hA : star (sv T.A.b T.A.e) ⬝ᵥ (gA *ᵥ fun i => x (Sum.inl i)) = 0)
    (hB : star (sv T.B.b T.B.e) ⬝ᵥ (gB *ᵥ fun i => x (Sum.inr (Sum.inl i))) = 0)
    (hC : star (sv T.C.b T.C.e) ⬝ᵥ (gC *ᵥ fun i => x (Sum.inr (Sum.inr i))) = 0) : RotOK T x := by
  rw [star_sv] at hA hB hC
  refine ⟨_, hg, ?_, ?_, ?_⟩
  · rw [← hA]; congr 1; funext i; exact blk3_mulVec_apply_inl _ _ _ _ _
  · rw [← hB]; congr 1; funext i; exact blk3_mulVec_apply_inl' _ _ _ _ _
  · rw [← hC]; congr 1; funext i; exact blk3_mulVec_apply_inr' _ _ _ _ _

/-- a rotation in `SU(m)` as an exponential -/
theorem exists_rot_exp (hm : 2 ≤ m) {ι : Type*} [Fintype ι] (hcard : Fintype.card ι < m) (v : ι → Fin m → ℂ)
    {w : Fin m → ℂ} (hw : star w ⬝ᵥ w = 1) :
    ∃ X : suLie m, ∀ j, star w ⬝ᵥ (NormedSpace.exp (X : Matrix (Fin m) (Fin m) ℂ) *ᵥ v j) = 0 := by
  obtain ⟨h, hh, hv⟩ := exists_rot hm hcard v hw
  obtain ⟨X, hX1, hX2, rfl⟩ := suExp (Fin m) h hh
  exact ⟨⟨X, hX1, hX2⟩, hv⟩

/-- **`cor:w3-rotate`** -/
theorem rotate (h : ListsOK T)
    (hn : m₁ = 3 → m₂ = 3 → m₃ = 3 → ¬ (Twin T.A T.B ∧ Twin T.A T.C)) (x : Idx m₁ m₂ m₃ → ℂ) : RotOK T x := by
  obtain ⟨c₁, c₂, c₃⟩ := h.counts
  have hw₁ := star_sv_dot T.A (by omega)
  have hw₂ := star_sv_dot T.B (by omega)
  have hw₃ := star_sv_dot T.C (by omega)
  obtain ⟨o1, o2, o3⟩ := lieH_onto h
  set x₁ : Fin m₁ → ℂ := fun i => x (Sum.inl i)
  set x₂ : Fin m₂ → ℂ := fun i => x (Sum.inr (Sum.inl i))
  set x₃ : Fin m₃ → ℂ := fun i => x (Sum.inr (Sum.inr i))
  have hstab : ∀ a b c, (a, (b, c)) ∈ lieH T → (AdR hw₁ a, (AdR hw₂ b, AdR hw₃ c)) ∈ lieH T := by
    intro a b c habc
    refine lieH_conj (gA := Rf _) (gB := Rf _) (gC := Rf _) (gA' := Rfi _) (gB' := Rfi _) (gC' := Rfi _) ?_
      (Rf_mul_Rfi_sv _ h.mA) (Rf_mul_Rfi_sv _ h.mB) (Rf_mul_Rfi_sv _ h.mC) habc rfl rfl rfl
    rw [Rf_sv _ h.mA, Rf_sv _ h.mB, Rf_sv _ h.mC]; exact jR_memG
  rcases blocks_algebra (by omega) (by omega) (by omega) hw₁ hw₂ hw₃ (lieH T) o1 o2 o3 hstab with
    hall | ⟨rfl, P, hP, hPw, hiff⟩ | ⟨rfl, P, hP, hPw, hiff⟩ | ⟨rfl, P, hP, hPw, hiff⟩ |
      ⟨rfl, rfl, P, Q, hP, hPw, hQ, hQw, hiff⟩
  · obtain ⟨X, hX⟩ := exists_rot_exp (by omega) (by simp; omega) (fun _ : Fin 1 => x₁) hw₁
    obtain ⟨Y, hY⟩ := exists_rot_exp (by omega) (by simp; omega) (fun _ : Fin 1 => x₂) hw₂
    obtain ⟨Z, hZ⟩ := exists_rot_exp (by omega) (by simp; omega) (fun _ : Fin 1 => x₃) hw₃
    exact rotOK_of (exp_lieH (hall X Y Z)) (hX 0) (hY 0) (hZ 0)
  · obtain ⟨X, hX⟩ := exists_rot_exp (by omega) (by simp; omega) ![x₁, Pᴴ *ᵥ x₂] hw₁
    obtain ⟨Z, hZ⟩ := exists_rot_exp (by omega) (by simp; omega) (fun _ : Fin 1 => x₃) hw₃
    obtain ⟨Y, Z', hYZ⟩ := o1 X
    have hY := (hiff _ _ _).mp hYZ
    refine rotOK_of (exp_lieH ((hiff X Y Z).mpr hY)) (hX 0) ?_ (hZ 0)
    rw [hY, exp_conj_unitary hP]
    exact rot_conj hP hPw (hX 1)
  · obtain ⟨X, hX⟩ := exists_rot_exp (by omega) (by simp; omega) ![x₁, Pᴴ *ᵥ x₃] hw₁
    obtain ⟨Y, hY⟩ := exists_rot_exp (by omega) (by simp; omega) (fun _ : Fin 1 => x₂) hw₂
    obtain ⟨Y', Z, hYZ⟩ := o1 X
    have hZ := (hiff _ _ _).mp hYZ
    refine rotOK_of (exp_lieH ((hiff X Y Z).mpr hZ)) (hX 0) (hY 0) ?_
    rw [hZ, exp_conj_unitary hP]
    exact rot_conj hP hPw (hX 1)
  · obtain ⟨Y, hY⟩ := exists_rot_exp (by omega) (by simp; omega) ![x₂, Pᴴ *ᵥ x₃] hw₂
    obtain ⟨X, hX⟩ := exists_rot_exp (by omega) (by simp; omega) (fun _ : Fin 1 => x₁) hw₁
    obtain ⟨X', Z, hYZ⟩ := o2 Y
    have hZ := (hiff _ _ _).mp hYZ
    refine rotOK_of (exp_lieH ((hiff X Y Z).mpr hZ)) (hX 0) (hY 0) ?_
    rw [hZ, exp_conj_unitary hP]
    exact rot_conj hP hPw (hY 1)
  · by_cases h4 : 4 ≤ m₁
    · obtain ⟨X, hX⟩ := exists_rot_exp (by omega) (by simp; omega) ![x₁, Pᴴ *ᵥ x₂, Qᴴ *ᵥ x₃] hw₁
      obtain ⟨Y, Z, hYZ⟩ := o1 X
      obtain ⟨hY, hZ⟩ := (hiff _ _ _).mp hYZ
      refine rotOK_of (exp_lieH hYZ) (hX 0) ?_ ?_
      · rw [hY, exp_conj_unitary hP]; exact rot_conj hP hPw (hX 1)
      · rw [hZ, exp_conj_unitary hQ]; exact rot_conj hQ hQw (hX 2)
    · -- three lists of count three in one block are mutual translates
      exfalso
      have h3 : m₁ = 3 := by omega
      -- conjugation by an element of `G` respects the graph
      have rel : ∀ gA gB gC : Matrix (Fin m₁) (Fin m₁) ℂ, blk3 gA gB gC ∈ closureUV (gU T) (gV T) →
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
      exact hn h3 h3 h3
        ⟨⟨P, hP, fun A hA => (rU A hA).1, fun A hA => (rV A hA).1⟩,
          ⟨Q, hQ, fun A hA => (rU A hA).2, fun A hA => (rV A hA).2⟩⟩

end QA
