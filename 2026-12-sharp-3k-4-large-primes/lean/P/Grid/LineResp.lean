import P.Grid.LineSpec

/-!
# Grid/LineResp — B2.10 from claim (1) and the separation of the residual vector

gradientoverlap.md l.135–172. With `j(v) = 0` (second half of claim (1)) the list sums of the kernel
of the local test `ι_v S + ι_p J` form the line through `σp − κ(v)`, where `κ(v)` is the vector of
the residual alternating form on the sums (`Grid/LineAlg.lean`, proved, no genericity needed
beyond `j = 0`, which holds at generic `v ∈ E` by `jzero_generically`).

The remaining step of the source is that `−κ` is given by **separated, homogeneous rational
functions** (l.152–172: "the coordinates can be separated", proved there with the whole-grid
vectors `Ẏ_i Y_j − Ẏ_j Y_i`, then degree one by scaling). It is the named hypothesis
`ResidualResponse T Rsp`: generically on `E`, the denominators do not vanish and the residual
form is `x·M y = σx · (−F(v) × σy)` on `K₀`. By `kappa_unique` this says exactly that the residual
vector of `ι_v S` is `−F(v)`.

* `isLineResponse_of_residual : jOf T genE = 0 → ResidualResponse T Rsp → IsLineResponse T Rsp`.
Consequences (`claim3Large_of_residual`, `upper_of_residual`) are in `Grid/Claim3Line.lean`.
-/

open Matrix Module Finset MvPolynomial

noncomputable section

namespace Circle.Grid

variable {m₁ m₂ m₃ : ℕ}

/-- **separation of the residual vector** (gradientoverlap.md l.141–172), named hypothesis: the
residual alternating form of `ι_v S` on the list sums is `−F(v) ×` for a separated homogeneous
rational response `F`, at generic `v ∈ E` -/
def ResidualResponse (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) : Prop :=
  Generically (σ := Idx m₁ m₂ m₃) (K := ℂ) fun x =>
    (∀ l, eval (projE' x) (Rsp.den l) ≠ 0) ∧
    ∀ y, InK0 (contract (T.Sexp (F := ℂ)) (projE' x)) y → ∀ z,
      z ⬝ᵥ (contract (T.Sexp (F := ℂ)) (projE' x) *ᵥ y) =
        uvec z ⬝ᵥ ((-fun l => Rsp.F l (projE' x)) ⨯₃ uvec y)

theorem exists_eval_ne_zero' {σ : Type*} (p : MvPolynomial σ ℂ) (hp : p ≠ 0) :
    ∃ x, eval x p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (MvPolynomial.funext fun x => by simp [h x])

/-- `ι_v S` is alternating -/
theorem dot_contract_self (T : Trio m₁ m₂ m₃) (v x : Idx m₁ m₂ m₃ → ℂ) :
    x ⬝ᵥ (contract (T.Sexp (F := ℂ)) v *ᵥ x) = 0 := by
  have h := contract_transpose (fun i j k => algebraMap ℝ ℂ (T.A.b i + T.B.b j + T.C.b k - T.K i j k)) v
  have e : x ⬝ᵥ (contract (T.Sexp (F := ℂ)) v *ᵥ x) =
      -(x ⬝ᵥ (contract (T.Sexp (F := ℂ)) v *ᵥ x)) := by
    conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose]
    rw [Trio.Sexp, h, neg_mulVec, neg_dotProduct, dotProduct_comm]
  exact self_eq_neg.1 e

/-- the projection of the `inl` variables, as polynomials -/
def projX : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃) ℂ :=
  projMat _ *ᵥ (fun w => X (Sum.inl w))

theorem eval_projX (xp : Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃ → ℂ) :
    (fun v => eval xp (projX v)) = projE' (fun a => xp (Sum.inl a)) := by
  have hx' : ∀ c, (eval xp) (algebraMap ℂ (MvPolynomial (Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃) ℂ) c) =
      algebraMap ℂ ℂ c := fun c => by simp
  funext v
  rw [projX, RingHom.map_mulVec, projMat_map (eval xp) hx', ← projE'_eq]
  congr 1
  funext w
  simp

theorem eval_bind_projX (xp : Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃ → ℂ)
    (p : MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    eval xp (aeval projX p) = eval (projE' (fun a => xp (Sum.inl a))) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, aeval_X, eval_X]
    rw [← congrFun (eval_projX xp) i]

/-- **B2.10**: the line property from `j(genE) = 0` and the separation of the residual vector -/
theorem isLineResponse_of_residual (MM : MatchedMinimum m₁ m₂ m₃)
    (hj : jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0)
    (Rsp : SeparatedResponse m₁ m₂ m₃) (hres : ResidualResponse MM.T Rsp) :
    IsLineResponse MM.T Rsp := by
  have h₁ : 0 < m₁ := by have := MM.counts.1; omega
  have h₂ : 0 < m₂ := by have := MM.counts.2.1; omega
  have h₃ : 0 < m₃ := by have := MM.counts.2.2; omega
  obtain ⟨g1, hg1, H1⟩ := jzero_generically MM.T hj
  obtain ⟨g2, hg2, H2⟩ := hres
  set Ls : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃) ℂ :=
    ∑ v ∈ univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = 0), X (Sum.inr v)
  set g3 := Ls * aeval projX (Rsp.den 0) + aeval projX (Rsp.num 0)
  have hLs : ∀ xp, eval xp Ls = listSum 0 (fun a => xp (Sum.inr a)) := fun xp => by
    simp [Ls, listSum_eq_filter']
  have hg3 : g3 ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero' g2 hg2
    have hd := (H2 x₀ hx₀).1 0
    set d := eval (projE' x₀) (Rsp.den 0)
    set n := eval (projE' x₀) (Rsp.num 0)
    set t := (1 - n) / d
    set xp₀ : Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃ → ℂ :=
      Sum.elim x₀ (fun a => if a = rep h₁ h₂ h₃ 0 then t else 0)
    intro h0
    have h3 := congrArg (eval xp₀) h0
    rw [map_zero, map_add, map_mul, hLs, eval_bind_projX, eval_bind_projX] at h3
    have hl : listSum 0 (fun a => xp₀ (Sum.inr a)) = t := by
      rw [listSum_eq_filter']
      simp only [xp₀, Sum.elim_inr]
      rw [Finset.sum_ite_eq']
      simp [listOf_rep h₁ h₂ h₃ 0]
    have hx : (fun a => xp₀ (Sum.inl a)) = x₀ := rfl
    rw [hl, hx] at h3
    have h4 : t * d + n = 1 := by simp only [t]; field_simp; ring
    exact one_ne_zero (h4.symm.trans h3)
  refine ⟨rename Sum.inl g1 * rename Sum.inl g2 * g3,
    mul_ne_zero (mul_ne_zero ((rename_injective _ Sum.inl_injective).ne_iff' (map_zero _) |>.2 hg1)
      ((rename_injective _ Sum.inl_injective).ne_iff' (map_zero _) |>.2 hg2)) hg3, ?_⟩
  intro xp hxp
  simp only [map_mul, mul_ne_zero_iff, eval_rename] at hxp
  obtain ⟨⟨e1, e2⟩, e3⟩ := hxp
  set x := fun a => xp (Sum.inl a)
  set p := fun a => xp (Sum.inr a)
  have hJ := H1 x e1
  obtain ⟨hden, hκ⟩ := H2 x e2
  refine ⟨hden, ?_⟩
  set κ : Fin 3 → ℂ := -fun l => Rsp.F l (projE' x)
  have hne : uvec p - κ ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    simp only [κ, Pi.sub_apply, Pi.neg_apply, sub_neg_eq_add, Pi.zero_apply] at h00
    change listSum 0 p + Rsp.F 0 (projE' x) = 0 at h00
    rw [map_add, map_mul, hLs, eval_bind_projX, eval_bind_projX] at e3
    apply e3
    have hd := hden 0
    simp only [SeparatedResponse.F] at h00
    rw [add_div' _ _ _ hd, div_eq_zero_iff] at h00
    exact h00.resolve_right hd
  have := map_ker_eq_span h₁ h₂ h₃ (dot_contract_self MM.T (projE' x)) hJ κ hκ p hne
  have hv : uvec p - κ = fun l => listSum l p + Rsp.F l (projE' x) := by
    funext l
    simp only [κ, Pi.sub_apply, Pi.neg_apply, sub_neg_eq_add]
    rfl
  rw [hv] at this
  exact this

end Circle.Grid
