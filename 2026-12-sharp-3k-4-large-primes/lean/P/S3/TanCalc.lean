import P.S3.TanPkg

/-!
# B3.9(b): calculus helpers

* polynomial evaluation along lines and its derivative (`hasDerivAt_eval_line`, `differentiable_eval`);
* `OnlyList` polynomials see one list (`evalZX_congr_list`, `pderiv_eq_zero_of_onlyList_tc`; renamed from `pderiv_eq_zero_of_onlyList'`, which ProjKernel also declares);
* lower semicontinuity of the rank of a continuous matrix family (`isOpen_rank_ge`);
* the library fact `GaussLinearFibre` (linear fibres of the Gauss map, with a holomorphic parameter).
-/

open Matrix Module Circle Fuchs Filter Topology MvPolynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace S3

/-- **library fact (linear fibres of the Gauss map; Griffiths–Harris, Algebraic geometry and local differential
geometry, Ann. Sci. ÉNS 12 (1979), §2; Akivis–Goldberg, Differential geometry of varieties with degenerate Gauss
maps, Springer 2004, Thm. 2.4)**, in the form used: for a holomorphic family `g(s, ·)` whose Hessian in the second
variable has constant rank on an open set `W`, the derivative `d_q g(s, ·)` is constant along small vectors of the
Hessian kernel, uniformly near each point of `W` (the fibres of `q ↦ d_q g(s, q)` are open pieces of affine spaces;
the uniformity comes from the constant rank theorem with parameters). -/
def GaussLinearFibre : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (g : ℂ → (ι → ℂ) → ℂ) (W : Set (ℂ × (ι → ℂ))) (r : ℕ),
    IsOpen W → DifferentiableOn ℂ (fun w : ℂ × (ι → ℂ) => g w.1 w.2) W →
    (∀ w ∈ W, (Matrix.of fun α β : ι =>
      fderiv ℂ (fun q => fderiv ℂ (g w.1) q (Pi.single β 1)) w.2 (Pi.single α 1)).rank = r) →
    ∀ w₀ ∈ W, ∃ δ > 0, ∀ (s : ℂ) (q : ι → ℂ), ‖s - w₀.1‖ < δ → ‖q - w₀.2‖ < δ →
      ∀ lam : ι → ℂ, (∀ β, fderiv ℂ (fun q' => fderiv ℂ (g s) q' β) q lam = 0) → ‖lam‖ < δ →
        ∀ β, fderiv ℂ (g s) (q + lam) β = fderiv ℂ (g s) q β

section Poly

variable {σ : Type*}

theorem hasDerivAt_eval_line (p : MvPolynomial σ ℂ) (x h : σ → ℂ) [Fintype σ] :
    HasDerivAt (fun s : ℂ => eval (x + s • h) p) (∑ o, eval x (pderiv o p) * h o) 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const (0 : ℂ) c
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p o hp =>
    have hl : HasDerivAt (fun s : ℂ => (x + s • h) o) (h o) 0 := by
      have := ((hasDerivAt_id (0 : ℂ)).mul_const (h o)).const_add (x o)
      simpa using this
    have := hp.mul hl
    simp only [map_mul, eval_X, zero_smul, add_zero] at this ⊢
    refine this.congr_deriv ?_
    have key : ∀ o', eval x (pderiv o' (p * X o)) = eval x (pderiv o' p) * x o + eval x p *
        (if o' = o then 1 else 0) := by
      intro o'
      rw [Derivation.leibniz, pderiv_X]
      by_cases h : o' = o
      · subst h; simp [mul_comm]; ring
      · simp [h, Pi.single_apply, Ne.symm h, mul_comm]
    simp only [key, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun o' _ => by ring

theorem differentiable_eval [Fintype σ] (p : MvPolynomial σ ℂ) :
    Differentiable ℂ (fun x : σ → ℂ => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using differentiable_const c
  | add p q hp hq => intro x; simp only [map_add]; exact (hp x).add (hq x)
  | mul_X p o hp => intro x; simp only [map_mul, eval_X]; exact (hp x).mul ((differentiable_apply o) x)

end Poly

variable {m₁ m₂ m₃ : ℕ}

theorem evalZX_congr_list {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {l : Fin 3} (hf : OnlyList l f) (z : ℂ)
    {x x' : Idx m₁ m₂ m₃ → ℂ} (h : ∀ a, listOf a = l → x a = x' a) : evalZX (z, x) f = evalZX (z, x') f := by
  simp only [evalZX]
  rw [eval_eq', eval_eq']
  refine Finset.sum_congr rfl fun c hc => ?_
  congr 1
  refine Finset.prod_congr rfl fun o _ => ?_
  rcases o with _ | a
  · rfl
  · by_cases ha : c (some a) = 0
    · rw [ha, pow_zero, pow_zero]
    · show x a ^ c (some a) = x' a ^ c (some a)
      rw [h a (hf c hc a ha)]

theorem pderiv_eq_zero_of_onlyList_tc {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {l : Fin 3} (hf : OnlyList l f)
    {a : Idx m₁ m₂ m₃} (ha : listOf a ≠ l) : pderiv (some a) f = 0 := by
  classical
  have hvars : some a ∉ f.vars := by
    intro hm
    rw [MvPolynomial.mem_vars_iff_mem_support] at hm
    obtain ⟨c, hc, hca⟩ := hm
    exact ha (hf c hc a (Finsupp.mem_support_iff.1 hca))
  exact MvPolynomial.pderiv_eq_zero_of_notMem_vars hvars

/-! ### lower semicontinuity of the rank -/

theorem isOpen_rank_ge {X ι : Type*} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
    {M : X → Matrix ι ι ℂ} {W : Set X} (hW : IsOpen W) (hM : ∀ α β, ContinuousOn (fun x => M x α β) W) (m : ℕ) :
    IsOpen {x ∈ W | m ≤ (M x).rank} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hxW, hx⟩
  obtain ⟨r, c, hrc⟩ := Circle.GenRank.exists_submatrix_det_ne_zero (M x)
  have hcont : ContinuousOn (fun x' => ((M x').submatrix r c).det) W := by
    have : ContinuousOn (fun x' => (M x').submatrix r c) W :=
      continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => hM (r i) (c j)
    exact (continuous_id.matrix_det).comp_continuousOn this
  have hev : ∀ᶠ x' in 𝓝 x, ((M x').submatrix r c).det ≠ 0 :=
    (hcont.continuousAt (hW.mem_nhds hxW)).eventually_ne hrc
  filter_upwards [hev, hW.mem_nhds hxW] with x' h1 h2
  exact ⟨h2, hx.trans (Circle.GenRank.le_rank_of_det_submatrix_ne_zero _ r c h1)⟩

/-- a point of locally constant rank -/
theorem exists_const_rank {X ι : Type*} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
    {M : X → Matrix ι ι ℂ} {B : Set X} (hB : IsOpen B) (hne : B.Nonempty)
    (hM : ∀ α β, ContinuousOn (fun x => M x α β) B) :
    ∃ m, ∃ x₀ ∈ B, IsOpen {x ∈ B | m ≤ (M x).rank} ∧ x₀ ∈ {x ∈ B | m ≤ (M x).rank} ∧
      ∀ x ∈ {x ∈ B | m ≤ (M x).rank}, (M x).rank = m := by
  classical
  have hbd : ∀ x, (M x).rank ≤ Fintype.card ι := fun x => Matrix.rank_le_card_width _
  have hex : ∃ k, ∃ x ∈ B, (M x).rank = k := ⟨_, hne.some, hne.some_mem, rfl⟩
  have hbdd : ∀ k, (∃ x ∈ B, (M x).rank = k) → k ≤ Fintype.card ι := fun k ⟨x, _, hx⟩ => hx ▸ hbd x
  set m := Nat.findGreatest (fun k => ∃ x ∈ B, (M x).rank = k) (Fintype.card ι)
  obtain ⟨k₀, hk₀⟩ := hex
  have hm : ∃ x ∈ B, (M x).rank = m :=
    Nat.findGreatest_spec (P := fun k => ∃ x ∈ B, (M x).rank = k) (hbdd k₀ hk₀) hk₀
  have hmax : ∀ x ∈ B, (M x).rank ≤ m := fun x hx =>
    Nat.le_findGreatest (hbd x) ⟨x, hx, rfl⟩
  obtain ⟨x₀, hx₀, hrk⟩ := hm
  exact ⟨m, x₀, hx₀, isOpen_rank_ge hB hM m, ⟨hx₀, hrk.ge⟩, fun x hx => le_antisymm (hmax x hx.1) hx.2⟩

end S3
