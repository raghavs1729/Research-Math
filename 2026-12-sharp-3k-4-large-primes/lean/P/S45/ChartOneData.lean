import P.S45.ChartOneField
import P.S45.Pt3Abs
import P.S45.Pt3Joint

/-!
# S45/ChartOneData — the finite data needed by `ptJoint_facts_of_hom`

`exists_ptData`: bases `b t` of the joint spaces with a nonzero maximal minor, a basis of `kerF` made of polynomial
kernel fields `Y j` with a nonzero maximal minor, representing matrices `A j`, a nonzero maximal minor of `ω`, and
separating indices for distinct eigenforms; all extra elements (entries of `b` and `A`, inverses of the minors and of
the separating differences) collected in a list `L`.
-/

open Matrix Module MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ}

/-- linearly independent rows have a nonvanishing maximal minor -/
theorem minor_of_li {F : Type*} [Field F] {n : Type*} [Fintype n] [DecidableEq n] {r : ℕ}
    (v : Fin r → n → F) (hv : LinearIndependent F v) :
    ∃ e : Fin r → n, (Matrix.of fun i j => v i (e j)).det ≠ 0 := by
  let M : Matrix (Fin r) n F := Matrix.of v
  have hc : r ≤ Module.finrank F (Submodule.span F (Set.range M.col)) := by
    have h1 : M.rank = r := by
      rw [← Matrix.finrank_span_range_row]
      have : M.row = v := rfl
      rw [this, finrank_span_eq_card hv, Fintype.card_fin]
    rw [← M.rank_transpose, ← Matrix.finrank_span_range_row, Matrix.row_transpose] at h1
    exact h1.ge
  obtain ⟨c, hcli⟩ := exists_li_of_le M.col hc
  refine ⟨c, ?_⟩
  have hP : LinearIndependent F (Matrix.of fun i j => v i (c j)).col := by
    have : (Matrix.of fun i j => v i (c j)).col = M.col ∘ c := by ext j i; rfl
    rw [this]; exact hcli
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_col_iff_isUnit.1 hP)).ne_zero

/-- a basis of a subspace, as vectors: members, spanning, nonzero maximal minor -/
theorem exists_basis_vecs {F : Type*} [Field F] {n : Type*} [Fintype n] [DecidableEq n]
    (W : Submodule F (n → F)) :
    ∃ (r : ℕ) (b : Fin r → n → F), (∀ j, b j ∈ W) ∧ W ≤ Submodule.span F (Set.range b) ∧
      ∃ e : Fin r → n, (Matrix.of fun i j => b i (e j)).det ≠ 0 := by
  let B := Module.finBasis F W
  refine ⟨_, fun j => (B j : n → F), fun j => (B j).2, ?_, ?_⟩
  · have : Set.range (fun j => (B j : n → F)) = W.subtype '' Set.range B := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, B.span_eq, Submodule.map_top, Submodule.range_subtype]
  · exact minor_of_li _ (B.linearIndependent.map' W.subtype (Submodule.ker_subtype _))

/-- finrank of `kerF` over `K̄` equals that of `Hgen` -/
theorem finrank_kerF_eq {T : Trio m₁ m₂ m₃} :
    Module.finrank (Kbar m₁ m₂ m₃) (kerF (Kbar m₁ m₂ m₃) T) =
      Module.finrank (Kzx m₁ m₂ m₃) (Hgen T) := by
  have h1 := finrank_ker_add_rank (contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T))
  have h2 := finrank_ker_add_rank (omegaGen T)
  have h3 : (contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).rank = (omegaGen T).rank := by
    rw [omega_eq_map, rank_map_field]
  change Module.finrank (Kbar m₁ m₂ m₃) (kerF (Kbar m₁ m₂ m₃) T) + _ = _ at h1
  change Module.finrank (Kzx m₁ m₂ m₃) (Hgen T) + _ = _ at h2
  omega

/-- polynomial kernel fields forming a basis of `kerF` -/
theorem exists_poly_basis (T : Trio m₁ m₂ m₃) :
    ∃ (r₀ : ℕ) (Y : Fin r₀ → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ),
      (∀ j, PolyKernelField T (Y j)) ∧
      kerF (Kbar m₁ m₂ m₃) T ≤
        Submodule.span (Kbar m₁ m₂ m₃) (Set.range fun j => toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a)) ∧
      (∃ e : Fin r₀ → Idx m₁ m₂ m₃,
        (Matrix.of fun i j => (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y i a)) (e j)).det ≠ 0) := by
  classical
  let B := Module.finBasis (Kzx m₁ m₂ m₃) (Hgen T)
  obtain ⟨β, hβ⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (MvPolynomial (ZX m₁ m₂ m₃) ℂ))
    (Finset.univ.image fun p : Fin (Module.finrank (Kzx m₁ m₂ m₃) (Hgen T)) × Idx m₁ m₂ m₃ =>
      (B p.1 : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) p.2)
  have hb' : ∀ j a, ∃ q : MvPolynomial (ZX m₁ m₂ m₃) ℂ,
      algebraMap _ (Kzx m₁ m₂ m₃) q =
        (β : MvPolynomial (ZX m₁ m₂ m₃) ℂ) • (B j : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) a := fun j a => by
    obtain ⟨q, hq⟩ := hβ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, a)))
    exact ⟨q, hq⟩
  choose Y hY using hb'
  set c : Kzx m₁ m₂ m₃ := algebraMap _ (Kzx m₁ m₂ m₃) (β : MvPolynomial (ZX m₁ m₂ m₃) ℂ) with hc
  have hc0 : c ≠ 0 := by
    rw [hc, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    exact nonZeroDivisors.coe_ne_zero β
  have hYB : ∀ j, (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a)) = c • (B j : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) := by
    intro j; funext a; rw [hY j a, Pi.smul_apply, Algebra.smul_def, smul_eq_mul]
  have hmem : ∀ j, (fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a)) ∈ Hgen T := by
    intro j; rw [hYB]; exact Submodule.smul_mem _ _ (B j).2
  obtain ⟨e, he⟩ := minor_of_li (fun j => (B j : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃))
    (B.linearIndependent.map' (Hgen T).subtype (Submodule.ker_subtype _))
  have hdet : (Matrix.of fun i j => (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y i a)) (e j)).det ≠ 0 := by
    have hM : (Matrix.of fun i j => (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y i a)) (e j)) =
        (algebraMap (Kzx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)).mapMatrix
          (c • Matrix.of fun i j => (B i : Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃) (e j)) := by
      ext i j
      simp only [toBar, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply]
      congr 1; exact congrFun (hYB i) (e j)
    rw [hM, ← RingHom.map_det, det_smul]
    exact (map_ne_zero _).2 <| mul_ne_zero (pow_ne_zero _ hc0) he
  refine ⟨_, Y, hmem, ?_, e, hdet⟩
  have hli := li_of_minor _ e hdet
  have hle : Submodule.span (Kbar m₁ m₂ m₃)
      (Set.range fun j => toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a)) ≤ kerF (Kbar m₁ m₂ m₃) T := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact toBar_mem (hmem j)
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_kerF_eq])
  exact heq.ge

theorem exists_ptData {T : Trio m₁ m₂ m₃} (ED : EigenData T) :
    ∃ (L : List (Kbar m₁ m₂ m₃)) (rt : Fin ED.n → ℕ) (b : ∀ t, Fin (rt t) → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃)
      (r₀ : ℕ) (Y : Fin r₀ → Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
      (A : Fin r₀ → Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) (Kbar m₁ m₂ m₃)),
      (∀ t j a, b t j a ∈ L) ∧
      (∀ t j, b t j ∈ jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t)) ∧
      (∀ t, jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t) ≤ Submodule.span (Kbar m₁ m₂ m₃) (Set.range (b t))) ∧
      (∀ t, ∃ e : Fin (rt t) → Idx m₁ m₂ m₃, (Matrix.of fun i j => b t i (e j)).det ≠ 0 ∧
        (Matrix.of fun i j => b t i (e j)).det⁻¹ ∈ L) ∧
      (∀ j, PolyKernelField T (Y j)) ∧
      kerF (Kbar m₁ m₂ m₃) T ≤
        Submodule.span (Kbar m₁ m₂ m₃) (Set.range fun j => toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a)) ∧
      (∃ e : Fin r₀ → Idx m₁ m₂ m₃,
        (Matrix.of fun i j => (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y i a)) (e j)).det ≠ 0 ∧
        (Matrix.of fun i j => (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y i a)) (e j)).det⁻¹ ∈ L) ∧
      (∀ j i l, A j i l ∈ L) ∧
      (∀ j, RepresentsF (Kbar m₁ m₂ m₃) T (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a))
        (Matrix.toLin' (A j))) ∧
      (∃ e₁ e₂ : Fin (contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).rank → Idx m₁ m₂ m₃,
        ((contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).submatrix e₁ e₂).det ≠ 0 ∧
        ((contract (T.tauZ (zF (Kbar m₁ m₂ m₃) T)) (xF (Kbar m₁ m₂ m₃) T)).submatrix e₁ e₂).det⁻¹ ∈ L) ∧
      (∀ s s', s ≠ s' → ∃ j,
        ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a)) ≠
          ED.lam s' (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a)) ∧
        (ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a)) -
          ED.lam s' (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a)))⁻¹ ∈ L) := by
  classical
  set K := Kbar m₁ m₂ m₃
  -- bases of the joint spaces
  have hB := fun t => exists_basis_vecs (jointSpace K T (ED.lam t))
  choose rt b hbm hbs e hbe using hB
  -- polynomial basis of the kernel
  obtain ⟨r₀, Y, hY, hYs, eY, hYe⟩ := exists_poly_basis T
  set hk : Fin r₀ → Idx m₁ m₂ m₃ → K := fun j => toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y j a) with hhk
  -- representing operators
  have hA : ∀ j, ∃ A : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) K, RepresentsF K T (hk j) (Matrix.toLin' A) := by
    intro j
    obtain ⟨A, hA⟩ := exists_rep (toBar_mem (hY j))
    exact ⟨LinearMap.toMatrix' A, by rw [Matrix.toLin'_toMatrix']; exact hA⟩
  choose A hA using hA
  -- minor of ω
  obtain ⟨e₁, e₂, hω⟩ := (le_rank_iff_minor
    (contract (T.tauZ (zF K T)) (xF K T)) (contract (T.tauZ (zF K T)) (xF K T)).rank).1 le_rfl
  -- the list
  let S : Finset K :=
    Finset.univ.image (fun p : (Σ t : Fin ED.n, Fin (rt t) × Idx m₁ m₂ m₃) => b p.1 p.2.1 p.2.2) ∪
    Finset.univ.image (fun t : Fin ED.n => (Matrix.of fun i j => b t i (e t j)).det⁻¹) ∪
    {(Matrix.of fun i j => hk i (eY j)).det⁻¹} ∪
    Finset.univ.image (fun p : Fin r₀ × Idx m₁ m₂ m₃ × Idx m₁ m₂ m₃ => A p.1 p.2.1 p.2.2) ∪
    {((contract (T.tauZ (zF K T)) (xF K T)).submatrix e₁ e₂).det⁻¹} ∪
    Finset.univ.image (fun p : Fin ED.n × Fin ED.n × Fin r₀ =>
      (ED.lam p.1 (hk p.2.2) - ED.lam p.2.1 (hk p.2.2))⁻¹)
  refine ⟨S.toList, rt, b, r₀, Y, A, ?_, hbm, hbs, ?_, hY, hYs, ⟨eY, hYe, ?_⟩, ?_, hA, ⟨e₁, e₂, hω, ?_⟩, ?_⟩
  · intro t j a
    rw [Finset.mem_toList]
    simp only [S, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨t, j, a⟩ : Σ t : Fin ED.n, Fin (rt t) × Idx m₁ m₂ m₃)))))))
  · intro t
    refine ⟨e t, hbe t, ?_⟩
    rw [Finset.mem_toList]
    simp only [S, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ t))))))
  · rw [Finset.mem_toList]
    simp only [S, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_singleton_self _))))
  · intro j i l
    rw [Finset.mem_toList]
    simp only [S, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ (j, i, l)))))
  · rw [Finset.mem_toList]
    simp only [S, Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_singleton_self _))
  · intro s s' hss
    have hex : ∃ j, ED.lam s (hk j) ≠ ED.lam s' (hk j) := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      apply hss
      apply lam_inj (ED := ED)
      intro v hv
      exact LinearMap.eqOn_span (s := Set.range hk) (f := ED.lam s) (g := ED.lam s')
        (by rintro _ ⟨j, rfl⟩; exact hcon j) (hYs hv)
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, hj, ?_⟩
    rw [Finset.mem_toList]
    simp only [S, Finset.mem_union]
    exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ (s, s', j)))

end S45

end Circle
