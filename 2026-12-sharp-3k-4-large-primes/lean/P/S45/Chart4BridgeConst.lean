import P.S45.Chart4BridgeLog

/-!
# S45/Chart4BridgeConst — the chart input (C) over `K̄` from its pointwise form

`PtConst V K0 Kt`: for every holomorphic family of vectors `h_q ∈ Kt q` (`q ∈ V`), at every `p ∈ V` the derivative of
`h` along any `g ∈ K0 p` lies in `Kt p + K0 p` (`lem:w2-leaves`, "Nearby points of `K_y`": the joint spaces at
`x' ∈ x + K_y` are `K_y/H_{x'}` and the weight spaces `V^χ`, independent of `x'`; this uses B4.2 at the point,
`Chart4Tri`).

`distConst_of_spec`: with spanning families `b₀` of `K_{s₀}` and `bt t` of each `K_t` (entries and their
`x`-derivatives in the subalgebra of a specialization, derivative compatibility for the entries of `bt t`) and
`PtConst` for each `t`, the input `DistConst ED Dx s₀` holds over `K̄`. Proof: by Leibniz it suffices that
`d_{b₀ k}(bt t l) ∈ K_t + K_{s₀}`; membership in the span of the columns of a matrix is the equality of two ranks,
which holds at a point where both ranks are attained (`Spec.exists_rank_val_eq`) by `PtConst`.
-/

open Matrix MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

/-- **the pointwise form of (C)** for one eigenform `t` -/
def PtConst (V : Set (ZX m₁ m₂ m₃ → ℂ)) (K0 Kt : (ZX m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) : Prop :=
  ∀ hf : (ZX m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ, (∀ a, DifferentiableOn ℂ (fun q => hf q a) V) →
    (∀ q ∈ V, hf q ∈ Kt q) → ∀ p ∈ V, ∀ g ∈ K0 p,
      (fun a => ∑ c, g c * pdx c (fun q => hf q a) p) ∈ Kt p ⊔ K0 p

/-- membership in the span of the columns from equal ranks -/
theorem mem_span_cols_of_rank {F : Type*} [Field F] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n F) (v : m → F) (h : (Matrix.of fun i (j : Option n) => Option.elim j (v i) (M i)).rank ≤ M.rank) :
    v ∈ Submodule.span F (Set.range M.col) := by
  set M' := Matrix.of fun i (j : Option n) => Option.elim j (v i) (M i)
  have hcolM : ∀ j, M.col j = M'.col (some j) := fun j => rfl
  have hle : Submodule.span F (Set.range M.col) ≤ Submodule.span F (Set.range M'.col) :=
    Submodule.span_mono fun x ⟨j, hj⟩ => ⟨some j, by rw [← hj, hcolM]⟩
  have hrk : ∀ (A : Matrix m n F), A.rank = Module.finrank F (Submodule.span F (Set.range A.col)) := fun A => by
    rw [← A.rank_transpose, Matrix.rank_eq_finrank_span_row, Matrix.row_transpose]
  have hrk' : M'.rank = Module.finrank F (Submodule.span F (Set.range M'.col)) := by
    rw [← M'.rank_transpose, Matrix.rank_eq_finrank_span_row, Matrix.row_transpose]
  have heq := Submodule.eq_of_le_of_finrank_le hle (by rw [← hrk', ← hrk]; exact h)
  rw [heq]
  exact Submodule.subset_span ⟨none, rfl⟩

/-- the matrix whose columns are the vectors `bt l` and `b₀ j` -/
def colMat {r r₀ : ℕ} (bt : Fin r → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (b₀ : Fin r₀ → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) :
    Matrix (Idx m₁ m₂ m₃) (Fin r ⊕ Fin r₀) (Kbar m₁ m₂ m₃) :=
  Matrix.of fun a o => Sum.elim (fun l' => bt l' a) (fun j' => b₀ j' a) o

set_option maxHeartbeats 1000000 in
/-- **(C) over `K̄` from `PtConst` at the points of a specialization** -/
theorem distConst_of_spec {ED : EigenData T} {s₀ : Fin ED.n}
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}
    {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f)
    {r₀ : ℕ} (b₀ : Fin r₀ → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hb₀ : ∀ j a, b₀ j a ∈ specAlg f)
    (hb₀K : ∀ j, b₀ j ∈ jointSpace (Kbar m₁ m₂ m₃) T (ED.lam s₀))
    (hb₀sp : jointSpace (Kbar m₁ m₂ m₃) T (ED.lam s₀) ≤ Submodule.span (Kbar m₁ m₂ m₃) (Set.range b₀))
    (rt : Fin ED.n → ℕ) (bt : ∀ t, Fin (rt t) → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃)
    (hbt : ∀ t j a, bt t j a ∈ specAlg f) (hbtK : ∀ t j, bt t j ∈ jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t))
    (hbtsp : ∀ t, jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t) ≤ Submodule.span (Kbar m₁ m₂ m₃) (Set.range (bt t)))
    (hdbt : ∀ t j c a, Dx c (bt t j a) ∈ specAlg f)
    (hfn : ∀ t j a, DifferentiableOn ℂ (Sp.fn (bt t j a) (hbt t j a)) Sp.V)
    (hD : ∀ p (hp : p ∈ Sp.V) t j c a,
      pdx c (Sp.fn (bt t j a) (hbt t j a)) p = Sp.val hp (Dx c (bt t j a)) (hdbt t j c a))
    (hPt : ∀ t, PtConst Sp.V (Sp.KptF b₀ hb₀) (Sp.KptF (bt t) (hbt t))) :
    DistConst ED Dx s₀ := by
  classical
  -- step 1: the basis vectors
  have hbasis : ∀ t j l, dvec Dx (b₀ j) (bt t l) ∈
      Submodule.span (Kbar m₁ m₂ m₃) (Set.range (colMat (bt t) b₀).col) := by
    intro t j l
    set M : Matrix (Idx m₁ m₂ m₃) (Fin (rt t) ⊕ Fin r₀) (Kbar m₁ m₂ m₃) := colMat (bt t) b₀
    set v := dvec Dx (b₀ j) (bt t l)
    have hMm : ∀ a o, M a o ∈ specAlg f := fun a o => by
      rcases o with l' | j'
      exacts [hbt t l' a, hb₀ j' a]
    have hvm : ∀ a, v a ∈ specAlg f := fun a => by
      show dDir Dx (b₀ j) (bt t l a) ∈ specAlg f
      exact Subalgebra.sum_mem _ fun c _ => mul_mem (hb₀ j c) (hdbt t l c a)
    set M' := Matrix.of fun a (o : Option (Fin (rt t) ⊕ Fin r₀)) => Option.elim o (v a) (M a)
    have hM'm : ∀ a o, M' a o ∈ specAlg f := fun a o => by
      rcases o with _ | o
      exacts [hvm a, hMm a o]
    apply mem_span_cols_of_rank
    obtain ⟨p, hp, hr', hr⟩ := Sp.exists_rank_val_eq M' hM'm M hMm
    rw [← hr', ← hr]
    -- at `p`: the value of `v` lies in the span of the values of the columns, by `PtConst`
    set hf : (ZX m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ := fun q a => Sp.fn (bt t l a) (hbt t l a) q
    have hhf : ∀ q ∈ Sp.V, hf q ∈ Sp.KptF (bt t) (hbt t) q := fun q hq => by
      rw [Sp.KptF_eq _ _ hq]
      have : hf q = Sp.valV hq (bt t l) (hbt t l) := by funext a; simp only [hf, Spec.fn, hq, dif_pos]; rfl
      rw [this]; exact Submodule.subset_span ⟨l, rfl⟩
    have hg : Sp.valV hp (b₀ j) (hb₀ j) ∈ Sp.KptF b₀ hb₀ p := by
      rw [Sp.KptF_eq _ _ hp]; exact Submodule.subset_span ⟨j, rfl⟩
    have H := hPt t hf (fun a => hfn t l a) hhf p hp _ hg
    have hvv : (fun a => ∑ c, Sp.valV hp (b₀ j) (hb₀ j) c * pdx c (fun q => hf q a) p) =
        fun a => Sp.val hp (v a) (hvm a) := by
      funext a
      rw [Sp.val_congr hp (show v a = ∑ c, b₀ j c * Dx c (bt t l a) from rfl) _
        (Subalgebra.sum_mem _ fun c _ => mul_mem (hb₀ j c) (hdbt t l c a)),
        Sp.val_sum hp _ _ (fun c => mul_mem (hb₀ j c) (hdbt t l c a))]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Sp.val_mul hp _ _ (hb₀ j c) (hdbt t l c a), ← hD p hp t l c a]
      rfl
    rw [hvv, Sp.KptF_eq _ _ hp, Sp.KptF_eq _ _ hp] at H
    -- the span of the values of the columns
    have hspan : Sp.Kpt (bt t) (hbt t) hp ⊔ Sp.Kpt b₀ hb₀ hp ≤
        Submodule.span ℂ (Set.range (Sp.valM hp M hMm).col) := by
      refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
      · rintro _ ⟨l', rfl⟩; exact Submodule.subset_span ⟨Sum.inl l', rfl⟩
      · rintro _ ⟨j', rfl⟩; exact Submodule.subset_span ⟨Sum.inr j', rfl⟩
    have hmem := hspan H
    have hval' : Sp.valM hp M' hM'm = Matrix.of fun a (o : Option (Fin (rt t) ⊕ Fin r₀)) =>
        Option.elim o (Sp.val hp (v a) (hvm a)) (Sp.valM hp M hMm a) := by
      ext a o; rcases o with _ | o <;> rfl
    rw [hval']
    -- equal spans of columns at `p`
    have hrk : ∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix (Idx m₁ m₂ m₃) n ℂ),
        A.rank = Module.finrank ℂ (Submodule.span ℂ (Set.range A.col)) := fun A => by
      rw [← A.rank_transpose, Matrix.rank_eq_finrank_span_row, Matrix.row_transpose]
    rw [hrk, hrk]
    refine (Submodule.finrank_mono ?_).trans le_rfl
    rw [Submodule.span_le]
    rintro _ ⟨o, rfl⟩
    rcases o with _ | o
    · exact hmem
    · exact Submodule.subset_span ⟨o, rfl⟩
  -- step 2: Leibniz and linearity
  intro g hg t h hh
  have hspanle : ∀ t, Submodule.span (Kbar m₁ m₂ m₃) (Set.range (colMat (bt t) b₀).col) ≤
      jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t) ⊔ jointSpace (Kbar m₁ m₂ m₃) T (ED.lam s₀) := fun t => by
    rw [Submodule.span_le]
    rintro _ ⟨o, rfl⟩
    rcases o with l' | j'
    · exact Submodule.mem_sup_left (hbtK t l')
    · exact Submodule.mem_sup_right (hb₀K j')
  set S := jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t) ⊔ jointSpace (Kbar m₁ m₂ m₃) T (ED.lam s₀)
  -- generators in the first slot
  have hgen : ∀ l, ∀ g' ∈ Submodule.span (Kbar m₁ m₂ m₃) (Set.range b₀), dvec Dx g' (bt t l) ∈ S := by
    intro l g' hg'
    induction hg' using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hspanle t (hbasis t j l)
    | zero =>
      have : dvec Dx 0 (bt t l) = 0 := by funext a; simp [dvec, dDir]
      rw [this]; exact S.zero_mem
    | add x y _ _ hx hy =>
      have : dvec Dx (x + y) (bt t l) = dvec Dx x (bt t l) + dvec Dx y (bt t l) := by
        funext a; simp only [dvec, Pi.add_apply]; exact dDir_add_dir x y _
      rw [this]; exact S.add_mem hx hy
    | smul c x _ hx =>
      have : dvec Dx (c • x) (bt t l) = c • dvec Dx x (bt t l) := by
        funext a; simp only [dvec, Pi.smul_apply, smul_eq_mul]; exact dDir_smul_dir c x _
      rw [this]; exact S.smul_mem c hx
  have hgK : g ∈ Submodule.span (Kbar m₁ m₂ m₃) (Set.range b₀) := hb₀sp hg
  have hhK := hbtsp t hh
  clear hh
  induction hhK using Submodule.span_induction with
  | mem x hx => obtain ⟨l, rfl⟩ := hx; exact hgen l g hgK
  | zero =>
    have : dvec Dx g 0 = 0 := by funext a; simp only [dvec, Pi.zero_apply]; exact dDir_zero g
    rw [this]; exact S.zero_mem
  | add x y hx' hy' hx hy =>
    rw [dvec_add]; exact S.add_mem hx hy
  | smul c x hx' hx =>
    rw [dvec_smul]
    have hxK : x ∈ jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t) :=
      (Submodule.span_le.2 (by rintro _ ⟨l, rfl⟩; exact hbtK t l)) hx'
    exact S.add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _ hxK)) (S.smul_mem c hx)

end S45

end Circle
