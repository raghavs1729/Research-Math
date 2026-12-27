import P.S3.Mult17GLine

/-!
# S3/Mult17GDim — the kernel at a generic point is spanned by the specializations of a basis of `H`;
# choice of `h₀`

* `generic_indep`: a `𝕂`-independent family of vectors specializes to a `ℂ`-independent family off a nonzero
  polynomial (complete to a square matrix with nonzero determinant; the determinant specializes);
* `ker_le_span`: linear algebra at a point (`r` independent kernel vectors, `n − r` vectors with independent images);
* `generic_ker_span`: off a nonzero polynomial, `ker ω_p` is spanned by the values of a basis of `H = ker ω`;
* `choose_h0`: at such a point `p₀` with `y₀ ∈ ker ω_{p₀}`, `ℓ₀(y₀) = 0`, `ℓ₀(w₀) ≠ 0`, `x = y₀ + w₀` and
  `d_x f(z₀, y₀) · w₀ ≠ 0`, there is a separating `h₀ ∈ H` regular at `p₀` with `d_x f(z₀, g₀) · w₀ ≠ 0`,
  `g₀ = h₀(p₀) − ℓ₀(h₀(p₀))/ℓ₀(w₀) · x` (the line `h_y + t(h_s − h_y)` between a lift of `y₀` and a separating
  vector meets each bad set in finitely many `t`).
-/

open Polynomial Circle Module S3.O15

noncomputable section

namespace S3.M17

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃

/-- specialization of a vector -/
def vval (p : ZX m₁ m₂ m₃ → ℂ) (h : Idx m₁ m₂ m₃ → K) : Idx m₁ m₂ m₃ → ℂ := fun a => val p (h a)

theorem generic_indep {ι : Type*} [Fintype ι] (v : ι → Idx m₁ m₂ m₃ → K) (hv : LinearIndependent K v) :
    Generic fun p : ZX m₁ m₂ m₃ → ℂ => (∀ i a, RegAt p (v i a) (val p (v i a))) ∧
      LinearIndependent ℂ fun i => vval p (v i) := by
  classical
  set S := Submodule.span K (Set.range v)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl S
  set bW := Module.finBasis K W
  set u : Fin (finrank K W) → Idx m₁ m₂ m₃ → K := fun j => (bW j : Idx m₁ m₂ m₃ → K)
  have hu : LinearIndependent K u := bW.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hspan : Submodule.span K (Set.range u) = W := by
    have : Set.range u = W.subtype '' Set.range bW := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, bW.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hvu : LinearIndependent K (Sum.elim v u) := hv.sum_type hu (by rw [hspan]; exact hW.disjoint)
  have hcard : Fintype.card (ι ⊕ Fin (finrank K W)) = Fintype.card (Idx m₁ m₂ m₃) := by
    rw [Fintype.card_sum, Fintype.card_fin, ← finrank_span_eq_card hv, Submodule.finrank_add_eq_of_isCompl hW,
      Module.finrank_fintype_fun_eq_card]
  set e := Fintype.equivOfCardEq hcard
  set A : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) K := Matrix.of fun a j => Sum.elim v u (e.symm j) a
  have hA : A.det ≠ 0 := by
    have hc : LinearIndependent K A.col := by
      have : A.col = Sum.elim v u ∘ e.symm := by funext j a; rfl
      rw [this]; exact hvu.comp _ e.symm.injective
    exact ((Matrix.isUnit_iff_isUnit_det A).1 (Matrix.linearIndependent_col_iff_isUnit.1 hc)).ne_zero
  refine ((Generic.forall fun j => Generic.forall fun a => generic_regAt (σ := ZX m₁ m₂ m₃) (A a j)).and
    (generic_val_ne_zero hA)).mono ?_
  rintro p ⟨hreg, hdreg, hdne⟩
  have hvA : ∀ i a, v i a = A a (e (Sum.inl i)) := fun i a => by simp [A]
  refine ⟨fun i a => by rw [hvA]; exact hreg _ _, ?_⟩
  set Ap : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ := Matrix.of fun a j => val p (A a j)
  have hdet : Ap.det ≠ 0 := by
    rw [(RegAt.det (Ap := Ap) fun a j => hreg j a).unique hdreg]; exact hdne
  have hc : LinearIndependent ℂ Ap.col :=
    Matrix.linearIndependent_col_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det Ap).2 (isUnit_iff_ne_zero.2 hdet))
  have := hc.comp (e ∘ Sum.inl) (e.injective.comp Sum.inl_injective)
  convert this using 1
  funext i a
  show val p (v i a) = _
  rw [hvA]; rfl

/-- linear algebra at a point -/
theorem ker_le_span {r s : ℕ} (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) ℂ) (b : Fin r → Idx m₁ m₂ m₃ → ℂ)
    (u : Fin s → Idx m₁ m₂ m₃ → ℂ) (hrs : r + s = Fintype.card (Idx m₁ m₂ m₃)) (hb : LinearIndependent ℂ b)
    (hbk : ∀ i, M.mulVec (b i) = 0) (hu : LinearIndependent ℂ fun j => M.mulVec (u j)) :
    LinearMap.ker M.mulVecLin ≤ Submodule.span ℂ (Set.range b) := by
  have hu' : LinearIndependent ℂ u := LinearIndependent.of_comp M.mulVecLin hu
  have hdisj : LinearMap.ker M.mulVecLin ⊓ Submodule.span ℂ (Set.range u) = ⊥ := by
    rw [eq_bot_iff]
    rintro g ⟨hg, hgu⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.1 hgu
    have h0 : ∑ j, c j • M.mulVec (u j) = 0 := by
      have := LinearMap.mem_ker.1 hg
      rw [map_sum] at this
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_smul] using this
    have hc := Fintype.linearIndependent_iff.1 hu c h0
    simp [hc]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker M.mulVecLin) (Submodule.span ℂ (Set.range u))
  rw [hdisj, finrank_bot, add_zero, finrank_span_eq_card hu', Fintype.card_fin] at h1
  have h2 := Submodule.finrank_le (LinearMap.ker M.mulVecLin ⊔ Submodule.span ℂ (Set.range u))
  rw [Module.finrank_fintype_fun_eq_card] at h2
  have hle : Submodule.span ℂ (Set.range b) ≤ LinearMap.ker M.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.2 (by rw [Matrix.mulVecLin_apply]; exact hbk i)
  have := Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_span_eq_card hb, Fintype.card_fin]; omega)
  rw [this]

/-- the basis vectors of `H` -/
def bvec (T : Trio m₁ m₂ m₃) (i : Fin (finrank K (Hgen T))) : Idx m₁ m₂ m₃ → K :=
  (Module.finBasis K (Hgen T) i : Idx m₁ m₂ m₃ → K)

theorem bvec_mem (T : Trio m₁ m₂ m₃) (i) : bvec T i ∈ Hgen T := (Module.finBasis K (Hgen T) i).2

/-- the generic conditions at a point -/
def GoodPt (T : Trio m₁ m₂ m₃) (p : ZX m₁ m₂ m₃ → ℂ) : Prop :=
  p none ≠ 0 ∧ (∀ i a, RegAt p (bvec T i a) (val p (bvec T i a))) ∧
    LinearMap.ker (omegaAt T p).mulVecLin ≤ Submodule.span ℂ (Set.range fun i => vval p (bvec T i))

theorem generic_goodPt (T : Trio m₁ m₂ m₃) : Generic (GoodPt T) := by
  classical
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Hgen T)
  set bW := Module.finBasis K W
  set u : Fin (finrank K W) → Idx m₁ m₂ m₃ → K := fun j => (bW j : Idx m₁ m₂ m₃ → K)
  have hu : LinearIndependent K u := bW.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hspan : Submodule.span K (Set.range u) = W := by
    have : Set.range u = W.subtype '' Set.range bW := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, bW.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hMu : LinearIndependent K fun j => (omegaGen T).mulVec (u j) := by
    have := hu.map (f := (omegaGen T).mulVecLin) (by rw [hspan]; exact hW.disjoint.symm)
    simpa [Function.comp_def, Matrix.mulVecLin_apply] using this
  have hb : LinearIndependent K (bvec T) :=
    (Module.finBasis K (Hgen T)).linearIndependent.map' (Hgen T).subtype (Submodule.ker_subtype _)
  have hcard : finrank K (Hgen T) + finrank K W = Fintype.card (Idx m₁ m₂ m₃) := by
    rw [Submodule.finrank_add_eq_of_isCompl hW, Module.finrank_fintype_fun_eq_card]
  refine (((generic_indep _ hb).and (generic_indep _ hMu)).and
    ((Generic.forall fun j => Generic.forall fun a => generic_regAt (σ := ZX m₁ m₂ m₃) (u j a)).and
      (Generic.ne_zero_poly (MvPolynomial.X none) (MvPolynomial.X_ne_zero _)))).mono ?_
  rintro p ⟨⟨⟨hbreg, hbind⟩, ⟨-, hMind⟩⟩, hureg, hz⟩
  have hz' : p none ≠ 0 := by simpa using hz
  refine ⟨hz', hbreg, ker_le_span _ _ (fun j => vval p (u j)) hcard hbind (fun i => ?_) ?_⟩
  · exact LinearMap.mem_ker.1 (mem_ker_spec T hz' (bvec_mem T i) (hbreg i))
  · convert hMind using 1
    funext j
    funext a
    exact ((regAt_mulVec (regAt_omega T hz') (hureg j) a).val_eq).symm

/-- the vector `h(p) − ℓ(h(p))/ℓ(w) · x` -/
def projAt (L w x g : Idx m₁ m₂ m₃ → ℂ) : Idx m₁ m₂ m₃ → ℂ :=
  g - ((∑ a, L a * g a) / (∑ a, L a * w a)) • x

theorem projAt_line (L w x y d : Idx m₁ m₂ m₃ → ℂ) (hLy : ∑ a, L a * y a = 0) (t : ℂ) :
    projAt L w x (y + t • d) = y + t • projAt L w x d := by
  have hs : ∑ a, L a * (y + t • d) a = t * ∑ a, L a * d a := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, hLy, zero_add,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [projAt, hs, smul_sub, smul_smul]
  rw [mul_div_assoc]
  abel

theorem lineBad_finite {F : Type*} [Field F] [Algebra ℂ F] (A B : F) (hAB : A + B ≠ 0) :
    {t : ℂ | A + algebraMap ℂ F t * B = 0}.Finite := by
  by_cases hB : B = 0
  · refine Set.Finite.subset Set.finite_empty fun t ht => ?_
    simp only [Set.mem_setOf_eq, hB, mul_zero, add_zero] at ht
    exact absurd (by rw [ht, hB, add_zero]) hAB
  · refine Set.Subsingleton.finite fun t ht t' ht' => ?_
    have : algebraMap ℂ F t * B = algebraMap ℂ F t' * B := by
      simp only [Set.mem_setOf_eq] at ht ht'; linear_combination ht - ht'
    exact (algebraMap ℂ F).injective (mul_right_cancel₀ hB this)

/-- **choice of `h₀`** at a good point -/
theorem choose_h0 (T : Trio m₁ m₂ m₃) (ED : EigenData T) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    {p₀ : ZX m₁ m₂ m₃ → ℂ} (hp₀ : GoodPt T p₀) {hs : Idx m₁ m₂ m₃ → K} (hsH : hs ∈ Hgen T)
    (hsep : ∀ s t, s ≠ t → ED.lam s (toBar hs) ≠ ED.lam t (toBar hs))
    (hsreg : ∀ a, RegAt p₀ (hs a) (val p₀ (hs a))) {y₀ w₀ L₀ : Idx m₁ m₂ m₃ → ℂ}
    (hy₀ : y₀ ∈ LinearMap.ker (omegaAt T p₀).mulVecLin) (hLy : ∑ a, L₀ a * y₀ a = 0)
    (hφ : ∑ a, MvPolynomial.eval (ptZX (p₀ none) y₀) (MvPolynomial.pderiv (some a) f) * w₀ a ≠ 0) :
    ∃ h₀ ∈ Hgen T, (∀ s t, s ≠ t → ED.lam s (toBar h₀) ≠ ED.lam t (toBar h₀)) ∧
      (∀ a, RegAt p₀ (h₀ a) (val p₀ (h₀ a))) ∧
      ∑ a, MvPolynomial.eval (ptZX (p₀ none) (projAt L₀ w₀ (fun a => p₀ (some a)) (vval p₀ h₀)))
        (MvPolynomial.pderiv (some a) f) * w₀ a ≠ 0 := by
  classical
  obtain ⟨hz, hbreg, hspan⟩ := hp₀
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.1 (hspan hy₀)
  set hy : Idx m₁ m₂ m₃ → K := ∑ i, algebraMap ℂ K (c i) • bvec T i
  have hyH : hy ∈ Hgen T := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (bvec_mem T i)
  have hyreg : ∀ a, RegAt p₀ (hy a) (y₀ a) := fun a => by
    rw [← hc]
    simp only [hy, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact RegAt.sum _ fun i _ => (RegAt.const (c i)).mul (hbreg i a)
  set s₀ := vval p₀ hs
  set x₀ : Idx m₁ m₂ m₃ → ℂ := fun a => p₀ (some a)
  set h : ℂ → Idx m₁ m₂ m₃ → K := fun t => hy + algebraMap ℂ K t • (hs - hy)
  have hH : ∀ t, h t ∈ Hgen T := fun t => (Hgen T).add_mem hyH ((Hgen T).smul_mem _ ((Hgen T).sub_mem hsH hyH))
  have hreg : ∀ t a, RegAt p₀ (h t a) (y₀ a + t * (s₀ a - y₀ a)) := fun t a =>
    (hyreg a).add ((RegAt.const t).mul ((hsreg a).sub (hyreg a)))
  have hval : ∀ t, vval p₀ (h t) = y₀ + t • (s₀ - y₀) := fun t => by
    funext a; simp only [vval, (hreg t a).val_eq, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  -- the polynomial in `t`
  set g₁ := projAt L₀ w₀ x₀ (s₀ - y₀)
  set P : ℂ[X] := ∑ a, lineC (MvPolynomial.pderiv (some a) f) (p₀ none) y₀ g₁ * C (w₀ a)
  have hPe : ∀ t, P.eval t = ∑ a, MvPolynomial.eval (ptZX (p₀ none) (projAt L₀ w₀ x₀ (vval p₀ (h t))))
      (MvPolynomial.pderiv (some a) f) * w₀ a := fun t => by
    rw [hval, projAt_line _ _ _ _ _ hLy]
    simp only [P, Polynomial.eval_finsetSum, eval_mul, eval_C, eval_lineC]
    rfl
  have hP0 : P ≠ 0 := by
    intro h0
    have := hPe 0
    rw [h0, eval_zero, hval, zero_smul, add_zero] at this
    have hpy : projAt L₀ w₀ x₀ y₀ = y₀ := by simp [projAt, hLy]
    rw [hpy] at this
    exact hφ this.symm
  -- the bad sets
  set Pairs := (Finset.univ : Finset (Fin ED.n × Fin ED.n)).filter fun q => q.1 ≠ q.2
  have hfin : ({t : ℂ | P.IsRoot t} ∪ ⋃ q ∈ Pairs, {t : ℂ | ED.lam q.1 (toBar (h t)) = ED.lam q.2 (toBar (h t))}).Finite := by
    refine Set.Finite.union ?_ (Set.Finite.biUnion Pairs.finite_toSet fun q hq => ?_)
    · exact (P.roots.toFinset.finite_toSet).subset fun t ht => by
        simpa [Multiset.mem_toFinset, mem_roots hP0] using ht
    · have hq' : q.1 ≠ q.2 := (Finset.mem_filter.1 hq).2
      set A := ED.lam q.1 (toBar hy) - ED.lam q.2 (toBar hy)
      set B := ED.lam q.1 (toBar (hs - hy)) - ED.lam q.2 (toBar (hs - hy))
      have hAB : A + B ≠ 0 := by
        have e1 : A + B = ED.lam q.1 (toBar hs) - ED.lam q.2 (toBar hs) := by
          simp only [A, B, ← lamK_apply, map_sub]; ring
        rw [e1, sub_ne_zero]; exact hsep _ _ hq'
      refine (lineBad_finite A B hAB).subset fun t ht => ?_
      simp only [Set.mem_setOf_eq] at ht ⊢
      have e2 : ∀ u, ED.lam u (toBar (h t)) = ED.lam u (toBar hy) +
          algebraMap K (Kbar m₁ m₂ m₃) (algebraMap ℂ K t) * ED.lam u (toBar (hs - hy)) := fun u =>
        lam_add_smul ED u hy (hs - hy) _
      rw [e2, e2] at ht
      rw [← IsScalarTower.algebraMap_apply] at ht
      simp only [A, B]; linear_combination ht
  obtain ⟨t, ht⟩ := (hfin.infinite_compl).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq, Set.mem_iUnion, not_or, not_exists] at ht
  refine ⟨h t, hH t, fun s s' hss' he => ht.2 (s, s') (by simp [Pairs, hss']) he, fun a => ?_, ?_⟩
  · have := hreg t a; rwa [← this.val_eq] at this
  · rw [← hPe]; exact ht.1

end S3.M17
