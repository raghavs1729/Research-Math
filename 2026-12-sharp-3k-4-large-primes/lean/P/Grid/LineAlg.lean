import P.Linalg.TensorFacts

/-!
# Grid/LineAlg — B2.10, the line of the local test when `j = 0` (gradientoverlap.md l.135–146)

For an alternating matrix `M` on `D = F^Idx` (later `M = ι_v S`) put
`K₀ = {y | M y ⊥ E}` (`InK0`), `E` the zero-sum space, and say `JZero M` if every `h ∈ E` with
`M h ⊥ E` has `M h = 0` (this is `j(v) = 0`: `S(v, H_v, ·)` vanishes on `D/E`).

* `exists_K0`: if `JZero M`, the list sums map `K₀` onto `F³` (the radical of `M` on `E` is killed
  by `M`, so the functional `e ↦ e·M g` on `E` is represented by some `e₀ ∈ E`).
* `exists_kappa`: if `JZero M`, the residual alternating form on the sums is a cross product:
  `x·M y = σx · (κ × σy)` for `y ∈ K₀` (`σ` = list sums).
* `ker_iff`: `(M + ι_p J) y = 0 ↔ y ∈ K₀ ∧ (σp − κ) × σy = 0`.
* `map_ker_eq_span`: hence `σ(ker(M + ι_p J)) = span{σp − κ}` whenever `σp ≠ κ`.

No genericity and no grid are used.
-/

open Matrix Module Finset

noncomputable section

namespace Circle.Grid

variable {F : Type*} [Field F] {m₁ m₂ m₃ : ℕ}

/-- a functional vanishing on the left kernel of a bilinear map is represented by it -/
theorem exists_rep_of_vanish {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (b : E →ₗ[F] Module.Dual F E) (f : Module.Dual F E) (hf : ∀ h, b h = 0 → f h = 0) :
    ∃ e, ∀ e', f e' = b e' e := by
  have hmem : f ∈ (LinearMap.ker b).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro h hh
    exact hf h hh
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
  obtain ⟨ψ, rfl⟩ := hmem
  exact ⟨(Module.evalEquiv F E).symm ψ, fun e' => by
    rw [LinearMap.dualMap_apply, apply_evalEquiv_symm_apply]⟩

/-- `M y ⊥ E` -/
def InK0 (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) F) (y : Idx m₁ m₂ m₃ → F) : Prop :=
  ∀ e ∈ (zeroSum : Submodule F (Idx m₁ m₂ m₃ → F)), e ⬝ᵥ (M *ᵥ y) = 0

/-- `j = 0`: the radical of `M` on `E` is killed by `M` -/
def JZero (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) F) : Prop :=
  ∀ h ∈ (zeroSum : Submodule F (Idx m₁ m₂ m₃ → F)), InK0 M h → M *ᵥ h = 0

variable {M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) F}

theorem skew_dot (halt : ∀ x, x ⬝ᵥ (M *ᵥ x) = 0) (x y : Idx m₁ m₂ m₃ → F) :
    x ⬝ᵥ (M *ᵥ y) = -(y ⬝ᵥ (M *ᵥ x)) := by
  have h := halt (x + y)
  simp only [mulVec_add, dotProduct_add, add_dotProduct, halt x, halt y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

theorem InK0.add {y y' : Idx m₁ m₂ m₃ → F} (h : InK0 M y) (h' : InK0 M y') : InK0 M (y + y') :=
  fun e he => by rw [mulVec_add, dotProduct_add, h e he, h' e he, add_zero]

theorem InK0.smul {y : Idx m₁ m₂ m₃ → F} (c : F) (h : InK0 M y) : InK0 M (c • y) :=
  fun e he => by rw [mulVec_smul, dotProduct_smul, h e he, smul_zero]

theorem InK0.sub {y y' : Idx m₁ m₂ m₃ → F} (h : InK0 M y) (h' : InK0 M y') : InK0 M (y - y') :=
  fun e he => by rw [mulVec_sub, dotProduct_sub, h e he, h' e he, sub_zero]

theorem InK0.sum {ι : Type*} (s : Finset ι) (y : ι → Idx m₁ m₂ m₃ → F)
    (h : ∀ i ∈ s, InK0 M (y i)) : InK0 M (∑ i ∈ s, y i) :=
  fun e he => by
    rw [mulVec_sum, dotProduct_sum]
    exact Finset.sum_eq_zero fun i hi => h i hi e he

theorem mem_zeroSum_of_uvec {x : Idx m₁ m₂ m₃ → F} (h : uvec x = 0) : x ∈ zeroSum := by
  rw [zeroSum_eq_ker]; exact h

/-- **the sums of `K₀` are everything** when `j = 0` -/
theorem exists_K0 (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (halt : ∀ x, x ⬝ᵥ (M *ᵥ x) = 0)
    (hj : JZero M) (s : Fin 3 → F) : ∃ y, InK0 M y ∧ uvec y = s := by
  obtain ⟨g, hg⟩ := uvec_surjective (F := F) h₁ h₂ h₃ s
  let E := (zeroSum : Submodule F (Idx m₁ m₂ m₃ → F))
  let b : E →ₗ[F] Module.Dual F E :=
    LinearMap.mk₂ F (fun e e' : E => (e : Idx m₁ m₂ m₃ → F) ⬝ᵥ (M *ᵥ (e' : Idx m₁ m₂ m₃ → F)))
      (fun a a' c => by simp [add_dotProduct]) (fun r a c => by simp [smul_dotProduct])
      (fun a c c' => by simp [mulVec_add, dotProduct_add])
      (fun r a c => by simp [mulVec_smul, dotProduct_smul])
  let f : Module.Dual F E :=
    { toFun := fun e => (e : Idx m₁ m₂ m₃ → F) ⬝ᵥ (M *ᵥ g)
      map_add' := fun a a' => by simp [add_dotProduct]
      map_smul' := fun r a => by simp [smul_dotProduct] }
  have hf : ∀ h, b h = 0 → f h = 0 := by
    intro h hh
    have hK : InK0 M (h : Idx m₁ m₂ m₃ → F) := by
      intro e he
      have := LinearMap.congr_fun hh ⟨e, he⟩
      simp only [b, LinearMap.mk₂_apply, LinearMap.zero_apply] at this
      rw [skew_dot halt, this, neg_zero]
    have h0 := hj h h.2 hK
    change (h : Idx m₁ m₂ m₃ → F) ⬝ᵥ (M *ᵥ g) = 0
    rw [skew_dot halt, h0, dotProduct_zero, neg_zero]
  obtain ⟨e₀, he₀⟩ := exists_rep_of_vanish b f hf
  refine ⟨g - e₀, fun e he => ?_, ?_⟩
  · have := he₀ ⟨e, he⟩
    simp only [f, b, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply] at this
    rw [mulVec_sub, dotProduct_sub, this, sub_self]
  · rw [map_sub, hg, uvec_of_mem e₀.2, sub_zero]

/-- lifts of the unit vectors -/
theorem uvec_single_rep (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (l : Fin 3) :
    uvec (Pi.single (rep h₁ h₂ h₃ l) (1 : F)) = Pi.single l 1 :=
  uvec_single l _ (listOf_rep h₁ h₂ h₃ l)

/-- decomposition along lifts of the unit vectors -/
theorem sub_sum_mem (ys : Fin 3 → Idx m₁ m₂ m₃ → F) (hys : ∀ l, uvec (ys l) = Pi.single l 1)
    (x : Idx m₁ m₂ m₃ → F) : x - ∑ l, uvec x l • ys l ∈ (zeroSum : Submodule F _) := by
  apply mem_zeroSum_of_uvec
  rw [map_sub, map_sum]
  simp_rw [map_smul, hys]
  funext l
  simp [Finset.sum_apply, Pi.single_apply]

/-- a skew `3 × 3` array is a cross product -/
theorem skew_sum_eq_cross (W : Fin 3 → Fin 3 → F) (hW : ∀ l l', W l l' = -W l' l)
    (hd : ∀ l, W l l = 0) (s t : Fin 3 → F) :
    ∑ l, ∑ l', s l * t l' * W l l' = s ⬝ᵥ (![W 2 1, W 0 2, W 1 0] ⨯₃ t) := by
  simp only [Fin.sum_univ_three, cross_apply, dotProduct, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, hd]
  rw [hW 0 1, hW 0 2, hW 1 2]
  ring

/-- the residual form on the sums is `κ ×` -/
def KappaProp (M : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) F) (κ : Fin 3 → F) : Prop :=
  ∀ y, InK0 M y → ∀ x, x ⬝ᵥ (M *ᵥ y) = uvec x ⬝ᵥ (κ ⨯₃ uvec y)

/-- **the residual vector from any lifts of the unit vectors** (`j = 0`) -/
theorem kappaProp_of_lifts (halt : ∀ x, x ⬝ᵥ (M *ᵥ x) = 0) (hj : JZero M)
    (ys : Fin 3 → Idx m₁ m₂ m₃ → F) (hysK : ∀ l, InK0 M (ys l))
    (hys : ∀ l, uvec (ys l) = Pi.single l 1) :
    KappaProp M ![ys 2 ⬝ᵥ (M *ᵥ ys 1), ys 0 ⬝ᵥ (M *ᵥ ys 2), ys 1 ⬝ᵥ (M *ᵥ ys 0)] := by
  set W : Fin 3 → Fin 3 → F := fun l l' => ys l ⬝ᵥ (M *ᵥ ys l')
  show KappaProp M ![W 2 1, W 0 2, W 1 0]
  intro y hy x
  rw [← skew_sum_eq_cross W (fun l l' => skew_dot halt _ _) (fun l => halt _)]
  -- `M y = Σ σy_l' M ys_l'`
  have hMy : M *ᵥ y = ∑ l', uvec y l' • M *ᵥ ys l' := by
    have hmem := sub_sum_mem ys hys y
    have hK : InK0 M (y - ∑ l', uvec y l' • ys l') :=
      hy.sub (InK0.sum _ _ fun l' _ => (hysK l').smul _)
    have := hj _ hmem hK
    rw [mulVec_sub, sub_eq_zero, mulVec_sum] at this
    rw [this]
    simp_rw [mulVec_smul]
  have hx : ∀ l', x ⬝ᵥ (M *ᵥ ys l') = ∑ l, uvec x l * W l l' := by
    intro l'
    have hmem := sub_sum_mem ys hys x
    have h0 := hysK l' _ hmem
    rw [sub_dotProduct, sub_eq_zero, sum_dotProduct] at h0
    rw [h0]
    simp_rw [smul_dotProduct, smul_eq_mul]
    rfl
  rw [hMy, dotProduct_sum]
  simp_rw [dotProduct_smul, hx, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => by ring

/-- **the residual form on the sums is a cross product** when `j = 0` -/
theorem exists_kappa (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (halt : ∀ x, x ⬝ᵥ (M *ᵥ x) = 0)
    (hj : JZero M) : ∃ κ : Fin 3 → F, ∀ y, InK0 M y → ∀ x,
      x ⬝ᵥ (M *ᵥ y) = uvec x ⬝ᵥ (κ ⨯₃ uvec y) := by
  choose ys hysK hys using fun l : Fin 3 => exists_K0 h₁ h₂ h₃ halt hj (Pi.single l (1 : F))
  exact ⟨_, kappaProp_of_lifts halt hj ys hysK hys⟩

/-- a matrix whose bilinear form vanishes is zero -/
theorem mulVec_eq_zero_of_dot {N : Matrix (Idx m₁ m₂ m₃) (Idx m₁ m₂ m₃) F} {y : Idx m₁ m₂ m₃ → F}
    (h : ∀ x, x ⬝ᵥ (N *ᵥ y) = 0) : N *ᵥ y = 0 := by
  funext v
  simpa [single_dotProduct] using h (Pi.single v 1)

/-- **the kernel of the local test** when the residual form is `κ ×` -/
theorem ker_iff (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (κ : Fin 3 → F)
    (hκ : ∀ y, InK0 M y → ∀ x, x ⬝ᵥ (M *ᵥ y) = uvec x ⬝ᵥ (κ ⨯₃ uvec y))
    (p y : Idx m₁ m₂ m₃ → F) :
    (M + contract Jform p) *ᵥ y = 0 ↔ InK0 M y ∧ (uvec p - κ) ⨯₃ uvec y = 0 := by
  have key : ∀ x, x ⬝ᵥ ((M + contract Jform p) *ᵥ y) =
      x ⬝ᵥ (M *ᵥ y) - uvec x ⬝ᵥ (uvec p ⨯₃ uvec y) := by
    intro x
    rw [add_mulVec, dotProduct_add, dot_contract_Jform, triple_product_permutation,
      ← cross_anticomm, dotProduct_neg, sub_eq_add_neg]
  constructor
  · intro h
    have hK : InK0 M y := by
      intro e he
      have := key e
      rw [h, dotProduct_zero, uvec_of_mem he, zero_dotProduct, sub_zero] at this
      exact this.symm
    refine ⟨hK, ?_⟩
    funext l
    obtain ⟨x, hx⟩ := uvec_surjective (F := F) h₁ h₂ h₃ (Pi.single l 1)
    have := key x
    rw [h, dotProduct_zero, hκ y hK, hx, ← dotProduct_sub, ← LinearMap.map_sub₂] at this
    simp only [single_dotProduct, LinearMap.map_sub₂, Pi.sub_apply,
      one_mul] at this
    rw [LinearMap.map_sub₂, Pi.sub_apply, Pi.zero_apply]
    linear_combination this
  · rintro ⟨hK, hc⟩
    apply mulVec_eq_zero_of_dot
    intro x
    rw [key, hκ y hK x, ← dotProduct_sub, ← LinearMap.map_sub₂,
      show κ - uvec p = -(uvec p - κ) by abel, LinearMap.map_neg₂, hc,
      neg_zero, dotProduct_zero]

/-- vectors with zero cross product with a nonzero `u` are multiples of `u` -/
theorem mem_span_of_cross_eq_zero {u s : Fin 3 → F} (hu : u ≠ 0) (h : u ⨯₃ s = 0) :
    s ∈ Submodule.span F {u} := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Pi.zero_apply] at h0 h1 h2
  rw [Submodule.mem_span_singleton]
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hu (funext hc)
  refine ⟨s i / u i, ?_⟩
  funext j
  simp only [Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi ⊢ <;>
    field_simp <;>
    first | linear_combination h0 | linear_combination -h0 | linear_combination h1 |
      linear_combination -h1 | linear_combination h2 | linear_combination -h2

/-- **the line of the local test** (gradientoverlap.md l.135–143): the list sums of the kernel
of `M + ι_p J` form the line through `σp − κ` -/
theorem map_ker_eq_span (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (halt : ∀ x, x ⬝ᵥ (M *ᵥ x) = 0)
    (hj : JZero M) (κ : Fin 3 → F)
    (hκ : ∀ y, InK0 M y → ∀ x, x ⬝ᵥ (M *ᵥ y) = uvec x ⬝ᵥ (κ ⨯₃ uvec y))
    (p : Idx m₁ m₂ m₃ → F) (hne : uvec p - κ ≠ 0) :
    Submodule.map uvec (LinearMap.ker (M + contract Jform p).mulVecLin) =
      Submodule.span F {uvec p - κ} := by
  ext s
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : (M + contract Jform p) *ᵥ y = 0 := hy
    exact mem_span_of_cross_eq_zero hne ((ker_iff h₁ h₂ h₃ κ hκ p y).1 hy').2
  · intro hs
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hs
    obtain ⟨y, hK, hy⟩ := exists_K0 h₁ h₂ h₃ halt hj (c • (uvec p - κ))
    refine ⟨y, ?_, hy⟩
    show (M + contract Jform p) *ᵥ y = 0
    exact (ker_iff h₁ h₂ h₃ κ hκ p y).2 ⟨hK, by rw [hy, map_smul, cross_self, smul_zero]⟩

/-- the vector `κ` is unique -/
theorem kappa_unique (h₁ : 0 < m₁) (h₂ : 0 < m₂) (h₃ : 0 < m₃) (halt : ∀ x, x ⬝ᵥ (M *ᵥ x) = 0)
    (hj : JZero M) {κ κ' : Fin 3 → F}
    (hκ : ∀ y, InK0 M y → ∀ x, x ⬝ᵥ (M *ᵥ y) = uvec x ⬝ᵥ (κ ⨯₃ uvec y))
    (hκ' : ∀ y, InK0 M y → ∀ x, x ⬝ᵥ (M *ᵥ y) = uvec x ⬝ᵥ (κ' ⨯₃ uvec y)) : κ = κ' := by
  have key : ∀ s t : Fin 3 → F, s ⬝ᵥ ((κ - κ') ⨯₃ t) = 0 := by
    intro s t
    obtain ⟨y, hK, hy⟩ := exists_K0 h₁ h₂ h₃ halt hj t
    obtain ⟨x, hx⟩ := uvec_surjective (F := F) h₁ h₂ h₃ s
    have := (hκ y hK x).symm.trans (hκ' y hK x)
    rw [hx, hy] at this
    rw [LinearMap.map_sub₂, dotProduct_sub, this, sub_self]
  have e := fun i j => key (Pi.single i 1) (Pi.single j 1)
  have e01 := e 0 1
  have e12 := e 1 2
  have e20 := e 2 0
  simp [single_dotProduct, cross_apply] at e01 e12 e20
  funext i
  fin_cases i
  · show κ 0 = κ' 0; linear_combination -e12
  · show κ 1 = κ' 1; linear_combination -e20
  · show κ 2 = κ' 2; linear_combination -e01

end Circle.Grid
