import P.QA.ImageLie
import P.QA.JointMono

/-!
# QA/BlockGroup — the joint monodromy closure and its Lie algebra (`thm:w3-blocks`, first paragraph of the proof)

`G = closureUV (gU T) (gV T)` is the closure of the joint monodromy group of three lists, in block-diagonal unitary
matrices; `𝔤 = lieOfClosure (gU T) (gV T)`.

* `G_blk`, `lie_blk`: elements of `G`, `𝔤` are block-diagonal (`blk3`); `exp_blk3`;
* `lie_onto`: every projection of `𝔤` contains `su(m_i)` (from `thm:w3-onelist`, `ListSU`, and `QA.onto_su`);
* `lieH`: `𝔥 = 𝔤 ∩ (su(m₁) ⊕ su(m₂) ⊕ su(m₃))` as a real Lie algebra; its projections are onto (`lieH_onto`, from
  `[su, su] = su`). The source uses `[𝔤, 𝔤]`; the intersection has the same properties.
-/

open Matrix Circle CirclePlan.Poly Fuchs Pointwise Filter Topology

namespace QA

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m₁ m₂ m₃ : ℕ}

local notation "Blk" => Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ

/-- the block with index map `e` -/
noncomputable def pr {m : ℕ} (e : Fin m → Idx m₁ m₂ m₃) : Blk →L[ℝ] Matrix (Fin m) (Fin m) ℂ where
  toFun M := M.submatrix e e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_id.matrix_submatrix e e

abbrev i₁ : Fin m₁ → Idx m₁ m₂ m₃ := Sum.inl
abbrev i₂ : Fin m₂ → Idx m₁ m₂ m₃ := fun j => Sum.inr (Sum.inl j)
abbrev i₃ : Fin m₃ → Idx m₁ m₂ m₃ := fun j => Sum.inr (Sum.inr j)

variable (X X' : Matrix (Fin m₁) (Fin m₁) ℂ) (Y Y' : Matrix (Fin m₂) (Fin m₂) ℂ) (Z Z' : Matrix (Fin m₃) (Fin m₃) ℂ)

@[simp] theorem pr_one : pr i₁ (blk3 X Y Z) = X := rfl
@[simp] theorem pr_two : pr i₂ (blk3 X Y Z) = Y := rfl
@[simp] theorem pr_three : pr i₃ (blk3 X Y Z) = Z := rfl

theorem blk3_one : blk3 (1 : Matrix (Fin m₁) (Fin m₁) ℂ) (1 : Matrix (Fin m₂) (Fin m₂) ℂ)
    (1 : Matrix (Fin m₃) (Fin m₃) ℂ) = 1 := by simp only [blk3, fromBlocks_one]

theorem blk3_add : blk3 X Y Z + blk3 X' Y' Z' = blk3 (X + X') (Y + Y') (Z + Z') := by
  simp only [blk3, fromBlocks_add, add_zero]

theorem blk3_sub : blk3 X Y Z - blk3 X' Y' Z' = blk3 (X - X') (Y - Y') (Z - Z') := by
  ext i j
  rcases i with i | i | i <;> rcases j with j | j | j <;> simp [blk3]

theorem blk3_smul (c : ℝ) : c • blk3 X Y Z = blk3 (c • X) (c • Y) (c • Z) := by
  simp only [blk3, fromBlocks_smul, smul_zero]

theorem blk3_pow (n : ℕ) : blk3 X Y Z ^ n = blk3 (X ^ n) (Y ^ n) (Z ^ n) := by
  induction n with
  | zero => simp only [pow_zero, blk3_one]
  | succ n ih => simp only [pow_succ, ih, blk3_mul]

theorem blk3_star : (blk3 X Y Z)ᴴ = blk3 Xᴴ Yᴴ Zᴴ := by
  simp only [blk3, fromBlocks_conjTranspose, conjTranspose_zero]

theorem blk3_zero : blk3 (0 : Matrix (Fin m₁) (Fin m₁) ℂ) (0 : Matrix (Fin m₂) (Fin m₂) ℂ)
    (0 : Matrix (Fin m₃) (Fin m₃) ℂ) = 0 := by simp only [blk3, fromBlocks_zero]

theorem continuous_blk3 : Continuous fun p : Matrix (Fin m₁) (Fin m₁) ℂ × Matrix (Fin m₂) (Fin m₂) ℂ ×
    Matrix (Fin m₃) (Fin m₃) ℂ => blk3 p.1 p.2.1 p.2.2 := by
  unfold blk3
  exact continuous_fst.matrix_fromBlocks continuous_const continuous_const
    ((continuous_fst.comp continuous_snd).matrix_fromBlocks continuous_const continuous_const
      (continuous_snd.comp continuous_snd))

theorem hasSum_expR {k : Type*} [Fintype k] [DecidableEq k] (M : Matrix k k ℂ) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • M ^ n) (NormedSpace.exp M) :=
  NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M

theorem exp_blk3 : NormedSpace.exp (blk3 X Y Z) =
    blk3 (NormedSpace.exp X) (NormedSpace.exp Y) (NormedSpace.exp Z) := by
  let f : Matrix (Fin m₁) (Fin m₁) ℂ × Matrix (Fin m₂) (Fin m₂) ℂ × Matrix (Fin m₃) (Fin m₃) ℂ →+ Blk :=
    { toFun := fun p => blk3 p.1 p.2.1 p.2.2
      map_zero' := blk3_zero
      map_add' := fun p q => (blk3_add _ _ _ _ _ _).symm }
  have h := ((hasSum_expR X).prodMk ((hasSum_expR Y).prodMk (hasSum_expR Z))).map f continuous_blk3
  refine (hasSum_expR (blk3 X Y Z)).unique (h.congr_fun ?_)
  intro n
  show _ = blk3 _ _ _
  rw [blk3_pow, blk3_smul]

/-- block-diagonal matrices -/
def blkSub (m₁ m₂ m₃ : ℕ) : Submodule ℝ (Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) where
  carrier := {M | ∃ X Y Z, M = blk3 X Y Z}
  add_mem' := by
    rintro _ _ ⟨X, Y, Z, rfl⟩ ⟨X', Y', Z', rfl⟩; exact ⟨_, _, _, blk3_add _ _ _ _ _ _⟩
  zero_mem' := ⟨0, 0, 0, blk3_zero.symm⟩
  smul_mem' := by rintro c _ ⟨X, Y, Z, rfl⟩; exact ⟨_, _, _, blk3_smul _ _ _ c⟩

theorem mem_blkSub {M : Blk} : M ∈ blkSub m₁ m₂ m₃ ↔ ∃ X Y Z, M = blk3 X Y Z := Iff.rfl

section group

variable (T : Trio m₁ m₂ m₃)

/-- a closed submonoid containing the generators contains the closure -/
theorem closureUV_sub {n : Type*} [Fintype n] [DecidableEq n] (u v : unitary (Matrix n n ℂ))
    (S : Submonoid (Matrix n n ℂ)) (hS : IsClosed (S : Set (Matrix n n ℂ))) (hu : (u : Matrix n n ℂ) ∈ S)
    (hv : (v : Matrix n n ℂ) ∈ S) : closureUV u v ⊆ S := by
  refine closure_minimal ?_ hS
  refine SetLike.coe_subset_coe.mpr (Submonoid.closure_le.mpr ?_)
  rintro _ (rfl | rfl)
  · exact hu
  · exact hv

theorem closureUV_unitary {n : Type*} [Fintype n] [DecidableEq n] (u v : unitary (Matrix n n ℂ)) :
    closureUV u v ⊆ unitary (Matrix n n ℂ) :=
  closureUV_sub u v _ Matrix.isCompact_unitary.isClosed u.2 v.2

theorem G_blk {g : Blk} (hg : g ∈ closureUV (gU T) (gV T)) : g ∈ blkSub m₁ m₂ m₃ := by
  let S : Submonoid Blk :=
    { carrier := blkSub m₁ m₂ m₃
      one_mem' := ⟨1, 1, 1, blk3_one.symm⟩
      mul_mem' := by
        rintro _ _ ⟨X, Y, Z, rfl⟩ ⟨X', Y', Z', rfl⟩; exact ⟨_, _, _, blk3_mul _ _ _ _ _ _⟩ }
  exact closureUV_sub _ _ S (blkSub m₁ m₂ m₃).closed_of_finiteDimensional ⟨_, _, _, rfl⟩
    ⟨_, _, _, blk3_mul _ _ _ _ _ _⟩ hg

theorem lie_blk {X : Blk} (hX : X ∈ lieOfClosure (gU T) (gV T)) : X ∈ blkSub m₁ m₂ m₃ := by
  refine deriv_mem (blkSub m₁ m₂ m₃) (c := fun t : ℝ => NormedSpace.exp (t • X)) ?_ fun t => G_blk T (hX t)
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  rwa [zero_smul, NormedSpace.exp_zero, one_mul] at h

theorem lie_skew {n : Type*} [Fintype n] [DecidableEq n] (u v : unitary (Matrix n n ℂ)) {X : Matrix n n ℂ}
    (hX : X ∈ lieOfClosure u v) : Xᴴ = -X := by
  have h : ∀ t : ℝ, NormedSpace.exp (t • Xᴴ) * NormedSpace.exp (t • X) = 1 := by
    intro t
    have hu := Matrix.mem_unitaryGroup_iff'.mp (closureUV_unitary u v (hX t))
    rwa [star_eq_conjTranspose, ← Matrix.exp_conjTranspose, conjTranspose_smul, star_trivial] at hu
  have hd := (hasDerivAt_exp_smul_const (𝕂 := ℝ) Xᴴ 0).mul (hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul, mul_one] at hd
  have hc : HasDerivAt ((fun t : ℝ => NormedSpace.exp (t • Xᴴ)) * fun t : ℝ => NormedSpace.exp (t • X)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : Matrix n n ℂ)).congr_of_eventuallyEq (Eventually.of_forall h)
  exact eq_neg_of_add_eq_zero_left (hd.unique hc)

theorem trace_blk3_skew (h : (blk3 X Y Z)ᴴ = -blk3 X Y Z) : Xᴴ = -X ∧ Yᴴ = -Y ∧ Zᴴ = -Z := by
  rw [blk3_star] at h
  exact ⟨congrArg (pr i₁) h, congrArg (pr i₂) h, congrArg (pr i₃) h⟩

/-- **the projections of `𝔤` contain `su(m_i)`** -/
theorem lie_onto {m : ℕ} (hm : 3 ≤ m) (e : Fin m → Idx m₁ m₂ m₃) (W : ArcList m)
    (hW : ListSU W) (hU : pr e (jU T) = Dm W.b)
    (hR : pr e (jR T) = Rm W.b W.e)
    (hmul : ∀ a ∈ blkSub m₁ m₂ m₃, ∀ b ∈ blkSub m₁ m₂ m₃, pr e (a * b) = pr e a * pr e b)
    (h1 : pr e (1 : Blk) = 1)
    (hexp : ∀ a ∈ blkSub m₁ m₂ m₃, pr e (NormedSpace.exp a) = NormedSpace.exp (pr e a)) :
    ∀ A ∈ suSet m, ∃ B ∈ lieOfClosure (gU T) (gV T), pr e B = A := by
  refine onto_su (by omega) (gU T) (gV T) (pr e) (blkSub m₁ m₂ m₃) (fun g hg => G_blk T hg)
    (fun X hX => lie_blk T hX) ?_ hmul h1 hexp (fun X hX => ?_) (fun D hD => ?_)
  · rintro _ ⟨X, Y, Z, rfl⟩ _ ⟨X', Y', Z', rfl⟩; exact ⟨_, _, _, blk3_mul _ _ _ _ _ _⟩
  · have h := lie_skew _ _ hX
    have h2 := congrArg (pr e) h
    rw [map_neg] at h2
    exact h2
  · have hcl : IsClosed (pr e '' closureUV (gU T) (gV T)) :=
      ((isCompact_closureUV _ _).image (pr e).continuous).isClosed
    refine closure_minimal ?_ hcl (hW hD)
    intro M hM
    have hjU : jU T ∈ closureUV (gU T) (gV T) := subset_closure (Submonoid.subset_closure (Or.inl rfl))
    have hjV : jU T * jR T ∈ closureUV (gU T) (gV T) := subset_closure (Submonoid.subset_closure (Or.inr rfl))
    refine Submonoid.closure_induction (motive := fun M _ => M ∈ pr e '' closureUV (gU T) (gV T)) ?_ ?_ ?_ hM
    · rintro _ (rfl | rfl)
      · exact ⟨_, hjU, hU⟩
      · refine ⟨_, hjV, ?_⟩
        have h2 := hmul (jU T) ⟨_, _, _, rfl⟩ (jR T) ⟨_, _, _, rfl⟩
        rw [hU, hR] at h2
        exact h2
    · exact ⟨1, one_mem_closureUV _ _, h1⟩
    · rintro _ _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a * b, mul_mem_closureUV _ _ _ ha _ hb, hmul _ (G_blk T ha) _ (G_blk T hb)⟩

/-- `𝔥 = 𝔤 ∩ (su(m₁) ⊕ su(m₂) ⊕ su(m₃))` -/
noncomputable def lieH : LieSubalgebra ℝ (suLie m₁ × (suLie m₂ × suLie m₃)) where
  carrier := {p | blk3 (p.1 : Matrix (Fin m₁) (Fin m₁) ℂ) (p.2.1 : Matrix (Fin m₂) (Fin m₂) ℂ)
    (p.2.2 : Matrix (Fin m₃) (Fin m₃) ℂ) ∈ lieOfClosure (gU T) (gV T)}
  add_mem' {p q} hp hq := by
    have := (lieOfClosure (gU T) (gV T)).add_mem hp hq
    rwa [blk3_add] at this
  zero_mem' := by
    have := (lieOfClosure (gU T) (gV T)).zero_mem
    rwa [← blk3_zero] at this
  smul_mem' c p hp := by
    have := (lieOfClosure (gU T) (gV T)).smul_mem c hp
    rwa [blk3_smul] at this
  lie_mem' {p q} hp hq := by
    have := lieOfClosure_bracket (gU T) (gV T) _ hp _ hq
    rw [blk3_mul, blk3_mul, blk3_sub] at this
    exact this

theorem mem_lieH (x : suLie m₁) (y : suLie m₂) (z : suLie m₃) :
    (x, (y, z)) ∈ lieH T ↔ blk3 (x : Matrix (Fin m₁) (Fin m₁) ℂ) (y : Matrix (Fin m₂) (Fin m₂) ℂ)
      (z : Matrix (Fin m₃) (Fin m₃) ℂ) ∈ lieOfClosure (gU T) (gV T) := Iff.rfl

/-- a bracket of elements of `𝔤` lies in `𝔥` -/
theorem bracket_mem_lieH {a b : Blk} (ha : a ∈ lieOfClosure (gU T) (gV T))
    (hb : b ∈ lieOfClosure (gU T) (gV T)) :
    ∃ p ∈ lieH T, blk3 (p.1 : Matrix (Fin m₁) (Fin m₁) ℂ) (p.2.1 : Matrix (Fin m₂) (Fin m₂) ℂ)
      (p.2.2 : Matrix (Fin m₃) (Fin m₃) ℂ) = a * b - b * a := by
  have hab := lieOfClosure_bracket (gU T) (gV T) _ ha _ hb
  have hsk := lie_skew _ _ hab
  obtain ⟨X, Y, Z, rfl⟩ := lie_blk T ha
  obtain ⟨X', Y', Z', rfl⟩ := lie_blk T hb
  rw [blk3_mul, blk3_mul, blk3_sub] at hab hsk ⊢
  obtain ⟨h1, h2, h3⟩ := trace_blk3_skew _ _ _ hsk
  have ht : ∀ {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℂ), (A * B - B * A).trace = 0 := fun A B => by
    rw [trace_sub, trace_mul_comm, sub_self]
  exact ⟨(⟨_, h1, ht _ _⟩, (⟨_, h2, ht _ _⟩, ⟨_, h3, ht _ _⟩)), hab, rfl⟩

theorem lieH_onto_aux {m : ℕ} (hm : 2 ≤ m) (e : Fin m → Idx m₁ m₂ m₃)
    (hmul : ∀ a ∈ blkSub m₁ m₂ m₃, ∀ b ∈ blkSub m₁ m₂ m₃, pr e (a * b) = pr e a * pr e b)
    (h : ∀ A ∈ suSet m, ∃ B ∈ lieOfClosure (gU T) (gV T), pr e B = A) :
    ∀ A ∈ suSet m, ∃ p ∈ lieH T, pr e (blk3 (p.1 : Matrix (Fin m₁) (Fin m₁) ℂ)
      (p.2.1 : Matrix (Fin m₂) (Fin m₂) ℂ) (p.2.2 : Matrix (Fin m₃) (Fin m₃) ℂ)) = A := by
  intro A hA
  let f : (suLie m₁ × (suLie m₂ × suLie m₃)) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ :=
    { toFun := fun p => pr e (blk3 (p.1 : Matrix (Fin m₁) (Fin m₁) ℂ)
        (p.2.1 : Matrix (Fin m₂) (Fin m₂) ℂ) (p.2.2 : Matrix (Fin m₃) (Fin m₃) ℂ))
      map_add' := fun p q => by rw [← map_add, blk3_add]; rfl
      map_smul' := fun c p => by rw [RingHom.id_apply, ← map_smul, blk3_smul]; rfl }
  have hle : Submodule.span ℝ {M | ∃ Y ∈ suSet m, ∃ Z ∈ suSet m, M = Y * Z - Z * Y} ≤
      (lieH T).toSubmodule.map f := by
    rw [Submodule.span_le]
    rintro M ⟨B, hB, C, hC, rfl⟩
    obtain ⟨b, hb, rfl⟩ := h B hB
    obtain ⟨c, hc, rfl⟩ := h C hC
    obtain ⟨p, hp, hpe⟩ := bracket_mem_lieH T hb hc
    refine ⟨p, hp, ?_⟩
    show pr e (blk3 _ _ _) = _
    rw [hpe, map_sub, hmul _ (lie_blk T hb) _ (lie_blk T hc), hmul _ (lie_blk T hc) _ (lie_blk T hb)]
  exact Submodule.mem_map.mp (hle (su_perfect hm hA))

variable {T}

/-- **the projections of `𝔥` are onto** -/
theorem lieH_onto (h : ListsOK T) :
    (∀ x, ∃ y z, (x, (y, z)) ∈ lieH T) ∧ (∀ y, ∃ x z, (x, (y, z)) ∈ lieH T) ∧
      ∀ z, ∃ x y, (x, (y, z)) ∈ lieH T := by
  have h1 : pr i₁ (1 : Blk) = 1 := by rw [← blk3_one]; rfl
  have h2 : pr i₂ (1 : Blk) = 1 := by rw [← blk3_one]; rfl
  have h3 : pr i₃ (1 : Blk) = 1 := by rw [← blk3_one]; rfl
  have mul1 : ∀ a ∈ blkSub m₁ m₂ m₃, ∀ b ∈ blkSub m₁ m₂ m₃, pr i₁ (a * b) = pr i₁ a * pr i₁ b := by
    rintro _ ⟨X, Y, Z, rfl⟩ _ ⟨X', Y', Z', rfl⟩; rw [blk3_mul]; rfl
  have mul2 : ∀ a ∈ blkSub m₁ m₂ m₃, ∀ b ∈ blkSub m₁ m₂ m₃, pr i₂ (a * b) = pr i₂ a * pr i₂ b := by
    rintro _ ⟨X, Y, Z, rfl⟩ _ ⟨X', Y', Z', rfl⟩; rw [blk3_mul]; rfl
  have mul3 : ∀ a ∈ blkSub m₁ m₂ m₃, ∀ b ∈ blkSub m₁ m₂ m₃, pr i₃ (a * b) = pr i₃ a * pr i₃ b := by
    rintro _ ⟨X, Y, Z, rfl⟩ _ ⟨X', Y', Z', rfl⟩; rw [blk3_mul]; rfl
  have o1 := lieH_onto_aux T (by have := h.counts.1; omega) i₁ mul1
    (lie_onto T h.counts.1 i₁ T.A h.pA rfl rfl mul1 h1 (by
      rintro _ ⟨X, Y, Z, rfl⟩; rw [exp_blk3]; rfl))
  have o2 := lieH_onto_aux T (by have := h.counts.2.1; omega) i₂ mul2
    (lie_onto T h.counts.2.1 i₂ T.B h.pB rfl rfl mul2 h2 (by
      rintro _ ⟨X, Y, Z, rfl⟩; rw [exp_blk3]; rfl))
  have o3 := lieH_onto_aux T (by have := h.counts.2.2; omega) i₃ mul3
    (lie_onto T h.counts.2.2 i₃ T.C h.pC rfl rfl mul3 h3 (by
      rintro _ ⟨X, Y, Z, rfl⟩; rw [exp_blk3]; rfl))
  refine ⟨fun x => ?_, fun y => ?_, fun z => ?_⟩
  · obtain ⟨⟨a, b, c⟩, hp, he⟩ := o1 x x.2
    have : a = x := Subtype.ext he
    exact ⟨b, c, this ▸ hp⟩
  · obtain ⟨⟨a, b, c⟩, hp, he⟩ := o2 y y.2
    have : b = y := Subtype.ext he
    exact ⟨a, c, this ▸ hp⟩
  · obtain ⟨⟨a, b, c⟩, hp, he⟩ := o3 z z.2
    have : c = z := Subtype.ext he
    exact ⟨a, b, this ▸ hp⟩

/-- `𝔥` is stable under conjugation by elements of `G` -/
theorem lieH_conj {gA gA' : Matrix (Fin m₁) (Fin m₁) ℂ} {gB gB' : Matrix (Fin m₂) (Fin m₂) ℂ}
    {gC gC' : Matrix (Fin m₃) (Fin m₃) ℂ} (hg : blk3 gA gB gC ∈ closureUV (gU T) (gV T))
    (hA : gA * gA' = 1) (hB : gB * gB' = 1) (hC : gC * gC' = 1)
    {x : suLie m₁} {y : suLie m₂} {z : suLie m₃} (h : (x, (y, z)) ∈ lieH T)
    {x' : suLie m₁} {y' : suLie m₂} {z' : suLie m₃}
    (hx : (x' : Matrix (Fin m₁) (Fin m₁) ℂ) = gA * (x : Matrix (Fin m₁) (Fin m₁) ℂ) * gA')
    (hy : (y' : Matrix (Fin m₂) (Fin m₂) ℂ) = gB * (y : Matrix (Fin m₂) (Fin m₂) ℂ) * gB')
    (hz : (z' : Matrix (Fin m₃) (Fin m₃) ℂ) = gC * (z : Matrix (Fin m₃) (Fin m₃) ℂ) * gC') :
    (x', (y', z')) ∈ lieH T := by
  have e1 : blk3 gA gB gC * blk3 gA' gB' gC' = 1 := by rw [blk3_mul, hA, hB, hC, blk3_one]
  have e2 : blk3 gA' gB' gC' * blk3 gA gB gC = 1 := mul_eq_one_comm.mp e1
  rw [mem_lieH, hx, hy, hz, ← blk3_mul, ← blk3_mul]
  exact fun s => lie_conj_mem _ (mul_mem_closureUV _ _) _ h ⟨_, _, e1, e2⟩ hg
    (inv_mem_closureUV _ _ ⟨_, _, e1, e2⟩ hg) s

/-- exponentials of `𝔥` lie in `G` -/
theorem exp_lieH {x : suLie m₁} {y : suLie m₂} {z : suLie m₃} (h : (x, (y, z)) ∈ lieH T) :
    blk3 (NormedSpace.exp (x : Matrix (Fin m₁) (Fin m₁) ℂ)) (NormedSpace.exp (y : Matrix (Fin m₂) (Fin m₂) ℂ))
      (NormedSpace.exp (z : Matrix (Fin m₃) (Fin m₃) ℂ)) ∈ closureUV (gU T) (gV T) := by
  have h1 := (mem_lieOfClosure _ _ _).mp ((mem_lieH T x y z).mp h) 1
  rw [one_smul] at h1
  rw [← exp_blk3]; exact h1

end group

end QA
