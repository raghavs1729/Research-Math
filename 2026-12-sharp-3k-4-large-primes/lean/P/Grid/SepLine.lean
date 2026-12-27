import P.Grid.SepResp
import P.Grid.LineLocal

/-!
# Grid/SepLine — the unseparated residual response and its line property

From `kappa_rational` (`κ = W/D` at generic points of `E`), translate the generic set so that it is
invariant under `projE'`: evaluate at `projE' x + c₀` (constants `c₀` per list, chosen by
`exists_specialize` so that the witness stays nonzero). This gives polynomials `N_l`, `D` with
`N_l(projE' x) = N_l(x)`, `D(projE' x) = D(x)` and, generically, `κ(projE' x) = −N(x)/D(x)`
(`exists_kappaRep`). The response `kresp` (`F_l = N_l/D`) has the line property `gIsLine`
(`kresp_line`, as `isLineResponse_of_residual`).
-/

open Matrix Module Finset MvPolynomial

noncomputable section

namespace Circle.Grid

variable {m₁ m₂ m₃ : ℕ}

/-- an invariant rational representative of the residual vector -/
structure KappaRep (T : Trio m₁ m₂ m₃) where
  N : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ
  D : MvPolynomial (Idx m₁ m₂ m₃) ℂ
  g : MvPolynomial (Idx m₁ m₂ m₃) ℂ
  g_ne : g ≠ 0
  N_inv : ∀ l x, eval (projE' x) (N l) = eval x (N l)
  D_inv : ∀ x, eval (projE' x) D = eval x D
  g_inv : ∀ x, eval (projE' x) g = eval x g
  spec : ∀ x, eval x g ≠ 0 → eval x D ≠ 0 ∧ JZero (contract (T.Sexp (F := ℂ)) (projE' x)) ∧
    KappaProp (contract (T.Sexp (F := ℂ)) (projE' x)) (fun l => -(eval x (N l) / eval x D))

/-- the substitution `x ↦ projE' x + c ∘ listOf` -/
def shiftSub (c : Fin 3 → ℂ) : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃) ℂ :=
  fun a => (projMat (MvPolynomial (Idx m₁ m₂ m₃) ℂ) *ᵥ fun w => X w) a + C (c (listOf a))

theorem eval_shiftSub (c : Fin 3 → ℂ) (x : Idx m₁ m₂ m₃ → ℂ) (p : MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    eval x (aeval (shiftSub c) p) = eval (fun a => projE' x a + c (listOf a)) p := by
  rw [eval_aeval_sub]
  have e : (fun a => eval x (shiftSub c a)) = fun a => projE' x a + c (listOf a) := by
    funext a
    have := congrFun (eval_projVec (σ := Idx m₁ m₂ m₃) id x) a
    simp only [id] at this
    simp only [shiftSub, map_add, eval_C]
    rw [this]
  rw [e]

theorem projE'_shift (c : Fin 3 → ℂ) (x : Idx m₁ m₂ m₃ → ℂ) :
    projE' (fun a => projE' x a + c (listOf a)) = projE' x := by
  rw [projE'_add_const, projE'_idem]

theorem eval_shiftSub_proj (c : Fin 3 → ℂ) (x : Idx m₁ m₂ m₃ → ℂ)
    (p : MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    eval (projE' x) (aeval (shiftSub c) p) = eval x (aeval (shiftSub c) p) := by
  rw [eval_shiftSub, eval_shiftSub, projE'_idem]

/-- **an invariant representative of the residual vector** -/
theorem exists_kappaRep (MM : MatchedMinimum m₁ m₂ m₃)
    (hj : jOf MM.T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0) : Nonempty (KappaRep MM.T) := by
  obtain ⟨Wn, Dd, -, g0, hg0, H0⟩ := kappa_rational MM hj
  -- the shifted witness in the variables `(x, c)`
  let R := MvPolynomial (Idx m₁ m₂ m₃ ⊕ Fin 3) ℂ
  let sh : Idx m₁ m₂ m₃ → R := fun a =>
    (projMat R *ᵥ fun w => X (Sum.inl w)) a + X (Sum.inr (listOf a))
  have esh : ∀ z : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ, (fun a => eval z (sh a)) =
      fun a => projE' (fun b => z (Sum.inl b)) a + z (Sum.inr (listOf a)) := by
    intro z; funext a
    simp only [sh, map_add, eval_X]
    rw [← congrFun (eval_projVec Sum.inl z) a]
  set G1 := aeval sh g0
  have hG1 : G1 ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero'' g0 hg0
    intro h0
    have := congrArg (eval (Sum.elim x₀ (lmean x₀))) h0
    rw [map_zero, eval_aeval_sub, esh] at this
    apply hx₀
    rw [← this]
    have e : (fun a => projE' (fun b => (Sum.elim x₀ (lmean x₀)) (Sum.inl b)) a +
        (Sum.elim x₀ (lmean x₀)) (Sum.inr (listOf a))) = x₀ := by
      funext a
      simp only [Sum.elim_inl, Sum.elim_inr]
      exact projE'_add_lmean x₀ a
    rw [e]
  obtain ⟨c₀, hc₀⟩ := exists_specialize G1 hG1
  have hspec : ∀ x, eval x (specialize c₀ G1) = eval x (aeval (shiftSub c₀) g0) := by
    intro x
    rw [eval_specialize, eval_aeval_sub, esh, eval_shiftSub]
    rfl
  have hg : aeval (shiftSub c₀) g0 ≠ 0 := by
    intro h0
    apply hc₀
    exact MvPolynomial.funext fun x => by rw [hspec, h0]
  have hN : ∀ (l : Fin 3) (x : Idx m₁ m₂ m₃ → ℂ),
      eval (projE' x) (-aeval (shiftSub c₀) (Wn l)) = eval x (-aeval (shiftSub c₀) (Wn l)) := by
    intro l x
    rw [map_neg, map_neg, eval_shiftSub_proj]
  have hS : ∀ x, eval x (aeval (shiftSub c₀) g0) ≠ 0 → eval x (aeval (shiftSub c₀) Dd) ≠ 0 ∧
      JZero (contract (MM.T.Sexp (F := ℂ)) (projE' x)) ∧
      KappaProp (contract (MM.T.Sexp (F := ℂ)) (projE' x))
        (fun l => -(eval x (-aeval (shiftSub c₀) (Wn l)) / eval x (aeval (shiftSub c₀) Dd))) := by
    intro x hx
    rw [eval_shiftSub] at hx
    obtain ⟨h1, h2, h3⟩ := H0 _ hx
    rw [projE'_shift] at h2 h3
    refine ⟨by rw [eval_shiftSub]; exact h1, h2, ?_⟩
    convert h3 using 2 with l
    rw [map_neg, eval_shiftSub, eval_shiftSub, neg_div, neg_neg]
  exact ⟨⟨fun l => -aeval (shiftSub c₀) (Wn l), aeval (shiftSub c₀) Dd, aeval (shiftSub c₀) g0, hg,
    hN, fun x => eval_shiftSub_proj c₀ x Dd, fun x => eval_shiftSub_proj c₀ x g0, hS⟩⟩

namespace KappaRep

variable {T : Trio m₁ m₂ m₃} (K : KappaRep T)

/-- the response `F_l = N_l / D` -/
def resp : GResp m₁ m₂ m₃ := ⟨K.N, fun _ => K.D⟩

theorem D_ne : K.D ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_eval_ne_zero'' K.g K.g_ne
  intro h
  exact (K.spec x hx).1 (by rw [h, map_zero])

theorem resp_F (l : Fin 3) (x : Idx m₁ m₂ m₃ → ℂ) :
    K.resp.F l (projE' x) = eval x (K.N l) / eval x K.D := by
  simp only [GResp.F, resp, K.N_inv, K.D_inv]

end KappaRep

/-- **the line property of the unseparated response** -/
theorem kresp_line (MM : MatchedMinimum m₁ m₂ m₃) (K : KappaRep MM.T) : gIsLine MM.T K.resp := by
  have h₁ : 0 < m₁ := by have := MM.counts.1; omega
  have h₂ : 0 < m₂ := by have := MM.counts.2.1; omega
  have h₃ : 0 < m₃ := by have := MM.counts.2.2; omega
  set Ls : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃) ℂ :=
    ∑ v ∈ univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = 0), X (Sum.inr v)
  set g3 := Ls * rename Sum.inl K.D + rename Sum.inl (K.N 0)
  have hLs : ∀ xp, eval xp Ls = listSum 0 (fun a => xp (Sum.inr a)) := fun xp => by
    simp [Ls, listSum_eq_filter']
  have hg3 : g3 ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero'' K.g K.g_ne
    have hd := (K.spec x₀ hx₀).1
    set d := eval x₀ K.D
    set n := eval x₀ (K.N 0)
    set t := (1 - n) / d
    set xp₀ : Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃ → ℂ :=
      Sum.elim x₀ (fun a => if a = rep h₁ h₂ h₃ 0 then t else 0)
    intro h0
    have h3 := congrArg (eval xp₀) h0
    rw [map_zero, map_add, map_mul, hLs, eval_rename, eval_rename] at h3
    have hl : listSum 0 (fun a => xp₀ (Sum.inr a)) = t := by
      rw [listSum_eq_filter']
      simp only [xp₀, Sum.elim_inr]
      rw [Finset.sum_ite_eq']
      simp [listOf_rep h₁ h₂ h₃ 0]
    have hx : xp₀ ∘ Sum.inl = x₀ := rfl
    rw [hl, hx] at h3
    have h4 : t * d + n = 1 := by simp only [t]; field_simp; ring
    exact one_ne_zero (h4.symm.trans h3)
  refine ⟨rename Sum.inl K.g * g3,
    mul_ne_zero ((rename_injective _ Sum.inl_injective).ne_iff' (map_zero _) |>.2 K.g_ne) hg3, ?_⟩
  intro xp hxp
  simp only [map_mul, mul_ne_zero_iff, eval_rename] at hxp
  obtain ⟨e1, e3⟩ := hxp
  set x := fun a => xp (Sum.inl a)
  set p := fun a => xp (Sum.inr a)
  have hx : xp ∘ Sum.inl = x := rfl
  rw [hx] at e1
  obtain ⟨hden, hJ, hκ⟩ := K.spec x e1
  refine ⟨fun l => by simp only [KappaRep.resp]; rw [K.D_inv]; exact hden, ?_⟩
  set κ : Fin 3 → ℂ := fun l => -(eval x (K.N l) / eval x K.D)
  have hne : uvec p - κ ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    simp only [κ, Pi.sub_apply, sub_neg_eq_add, Pi.zero_apply] at h00
    change listSum 0 p + eval x (K.N 0) / eval x K.D = 0 at h00
    rw [map_add, map_mul, hLs, eval_rename, eval_rename, hx] at e3
    apply e3
    rw [add_div' _ _ _ hden, div_eq_zero_iff] at h00
    exact h00.resolve_right hden
  have := map_ker_eq_span h₁ h₂ h₃ (dot_contract_self MM.T (projE' x)) hJ κ hκ p hne
  have hv : uvec p - κ = fun l => listSum l p + K.resp.F l (projE' x) := by
    funext l
    simp only [κ, Pi.sub_apply, sub_neg_eq_add, K.resp_F]
    rfl
  rw [hv] at this
  exact this

end Circle.Grid
