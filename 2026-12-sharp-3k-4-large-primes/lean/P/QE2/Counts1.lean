import P.QE2.Start
import P.QE2.Assemble
import P.QE.PhaseTwo3
import P.S5.CylAlg
import P.S5.TangFinal

/-!
# QE2/Counts1 — Block (D), algebraic part

`lem:w3-incidence`(c) (w3-roots.tex l.125–126): from `f(1,x) = c ∏_k F(ζ^k, x)` and `f(1,x) = u B`, `u ∤ B`, exactly
one factor `F(ζ^{k₀}, ·)` is divisible by `u`, the others do not vanish identically on `E`. At the grid point
`ξ = q^{n+1}` the phase `j` is `F(ζ^{j+n+1}, X(ξ))`; so (near a start where the other factors do not vanish) the
marked point `t_n` lies in exactly the phase `j` with `j + n + 1 ≡ k₀ (mod d)`, and each phase has `R/d` of them.
-/

open MvPolynomial Finset

noncomputable section

namespace Circle.QE2

open Circle Circle.S5 Circle.S5c Circle.QB Circle.QE

variable {m₁ m₂ m₃ : ℕ}

theorem atOne_rename_some (p : MvPolynomial (Idx m₁ m₂ m₃) ℂ) : atOne (rename some p) = p := by
  rw [atOne, MvPolynomial.aeval_rename]
  have : ((fun o : ZX m₁ m₂ m₃ => Option.elim o (1 : MvPolynomial (Idx m₁ m₂ m₃) ℂ) X) ∘ some) = X := by
    funext a; rfl
  rw [this, MvPolynomial.aeval_X_left_apply]

theorem onlyList_rename_uPoly (l : Fin 3) :
    OnlyList l (rename some (uPoly l) : MvPolynomial (ZX m₁ m₂ m₃) ℂ) := by
  classical
  intro c hc b hb
  rw [uPoly, map_sum] at hc
  obtain ⟨a, ha, hca⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hc)
  rw [rename_X, support_X, Finset.mem_singleton] at hca
  subst hca
  rw [Finsupp.single_apply] at hb
  split_ifs at hb with h
  · cases h; exact (Finset.mem_filter.mp ha).2
  · exact absurd rfl hb

/-- a factor not divisible by `u` does not vanish identically on `E` -/
theorem eGeneric_of_not_dvd (l : Fin 3) (hl : ∃ a : Idx m₁ m₂ m₃, listOf a = l)
    (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (hF : OnlyList l F) {ζ : ℂ} (hζ : ζ ≠ 0)
    (h : ¬ uPoly l ∣ atOne (rot ζ F)) : EGeneric (atOne (rot ζ F)) := by
  classical
  have hf : OnlyList l (rename some (uPoly l) * rot ζ F) :=
    onlyList_mul (onlyList_rename_uPoly l) (onlyList_rot hζ hF)
  have hB : atOne (rename some (uPoly l) * rot ζ F) = uPoly l * atOne (rot ζ F) := by
    have : atOne (rename some (uPoly l) * rot ζ F) =
        atOne (rename some (uPoly l : MvPolynomial (Idx m₁ m₂ m₃) ℂ)) * atOne (rot ζ F) := by
      simp only [atOne, map_mul]
    rw [this, atOne_rename_some]
  obtain ⟨v, hv0, hvB⟩ := exists_ker_list l hl _ hf _ hB h
  refine ⟨fun a => if listOf a = l then v a else 0, fun l' => ?_, hvB⟩
  simp only [listSum, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hl' : l' = l
  · subst hl'
    rw [← hv0]
    exact Finset.sum_congr rfl fun a ha => by rw [if_pos (Finset.mem_filter.mp ha).2]
  · exact Finset.sum_eq_zero fun a ha => by
      rw [if_neg (fun h => hl' ((Finset.mem_filter.mp ha).2 ▸ h))]

theorem EGeneric.one : EGeneric (1 : MvPolynomial (Idx m₁ m₂ m₃) ℂ) :=
  ⟨0, fun l => map_zero _, by simp⟩

theorem EGeneric.prod {ι : Type*} (s : Finset ι) (g : ι → MvPolynomial (Idx m₁ m₂ m₃) ℂ)
    (h : ∀ k ∈ s, EGeneric (g k)) : EGeneric (∏ k ∈ s, g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using EGeneric.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- **`f(1,x) = c ∏_k F(ζ^k, x)`** from the cover relation -/
theorem atOne_cover {d : ℕ} {f F : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (h7 : CoverRel d f F) :
    ∃ c : ℂ, c ≠ 0 ∧ atOne f = C c * ∏ k : Fin d, atOne (rot (zetaD d k) F) := by
  obtain ⟨c, r₁, r₂, hc, h⟩ := h7
  refine ⟨c, hc, MvPolynomial.funext fun x => ?_⟩
  have h' := congrArg (eval (fun o : ZX m₁ m₂ m₃ => Option.elim o 1 x)) h
  have hat : ∀ g : MvPolynomial (ZX m₁ m₂ m₃) ℂ, eval x (atOne g) = eval (fun o => Option.elim o 1 x) g := by
    intro g; rw [atOne, eval_aeval']
    refine congrArg (fun p => eval p g) (funext fun o => ?_); rcases o with _ | a <;> simp
  have hcov : eval (fun o : ZX m₁ m₂ m₃ => Option.elim o 1 x) (coverSubst d f) =
      eval (fun o => Option.elim o 1 x) f := by
    rw [coverSubst, eval_aeval']
    refine congrArg (fun p => eval p f) (funext fun o => ?_); rcases o with _ | a <;> simp
  simp only [map_mul, map_pow, eval_X, Option.elim_none, one_pow, one_mul, mul_one, eval_C, map_prod, hcov] at h'
  rw [hat, h', map_mul, eval_C, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [hat]; rfl

/-- **exactly one factor is divisible by `u`**: the others do not vanish identically on `E` -/
theorem exists_k0 {l : Fin 3} (hl : ∃ a : Idx m₁ m₂ m₃, listOf a = l) {d : ℕ}
    {f F : MvPolynomial (ZX m₁ m₂ m₃) ℂ} (hF : OnlyList l F) (h7 : CoverRel d f F)
    (B : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (hB : atOne f = uPoly l * B) (hBu : ¬ uPoly l ∣ B) :
    ∃ k0 : Fin d, ∀ k, k ≠ k0 → EGeneric (atOne (rot (zetaD d k) F)) := by
  classical
  obtain ⟨c, hc, hfc⟩ := atOne_cover h7
  set g : Fin d → MvPolynomial (Idx m₁ m₂ m₃) ℂ := fun k => atOne (rot (zetaD d k) F)
  have hζ : ∀ k : Fin d, zetaD d k ≠ 0 := fun k => Complex.exp_ne_zero _
  have hu0 := uPoly_ne_zero l hl
  by_cases hK : ∃ k, uPoly l ∣ g k
  · obtain ⟨k0, hk0⟩ := hK
    refine ⟨k0, fun k hk => eGeneric_of_not_dvd l hl F hF (hζ k) fun hdvd => hBu ?_⟩
    have h1 : uPoly l * uPoly l ∣ ∏ k, g k := by
      rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ k0)]
      exact mul_dvd_mul hk0 (dvd_trans hdvd
        (Finset.dvd_prod_of_mem g (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)))
    have h2 : uPoly l * uPoly l ∣ uPoly l * B := by
      rw [← hB, hfc]; exact dvd_mul_of_dvd_right h1 _
    exact (mul_dvd_mul_iff_left hu0).mp h2
  · push Not at hK
    exfalso
    obtain ⟨vs, hvs, hv⟩ := EGeneric.prod Finset.univ g fun k _ =>
      eGeneric_of_not_dvd l hl F hF (hζ k) (hK k)
    have h1 := congrArg (eval vs) hB
    rw [hfc, map_mul, map_mul, eval_C, eval_uPoly] at h1
    have h2 : ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), vs a = 0 := hvs l
    rw [h2, zero_mul] at h1
    exact mul_ne_zero hc hv h1

/-- the factor index of the phase `j` at the grid point `q^{n+1}` -/
def kidx (d : ℕ) (hd : 0 < d) (j : Fin d) (n : ℕ) : Fin d := ⟨((j : ℕ) + n + 1) % d, Nat.mod_lt _ hd⟩

theorem zeta_grid (Q d : ℕ) (hd : 0 < d) (hdQ : d ∣ Q) (j : Fin d) (n : Fin (Q / 4)) :
    zetaD d j * gp Q n ^ (Q / d) = zetaD d (kidx d hd j n) := by
  have hQ : (Q : ℂ) ≠ 0 := by
    obtain ⟨e, he⟩ := hdQ
    intro h
    have : Q = 0 := by exact_mod_cast h
    exact absurd (Nat.lt_of_lt_of_le (Fin.pos n) (Nat.div_le_self _ _)) (by omega)
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [gp, ← Complex.exp_nat_mul, zetaD, zetaD, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  have h1 := Nat.div_add_mod ((j : ℕ) + (n : ℕ) + 1) d
  simp only [kidx]
  generalize ((j : ℕ) + (n : ℕ) + 1) / d = q at h1 ⊢
  generalize ((j : ℕ) + (n : ℕ) + 1) % d = r at h1 ⊢
  refine ⟨(q : ℤ), ?_⟩
  have h2 : (((j : ℕ) : ℂ) + ((n : ℕ) : ℂ) + 1) = (d : ℂ) * (q : ℂ) + (r : ℂ) := by
    exact_mod_cast h1.symm
  rw [Nat.cast_div hdQ hd']
  push_cast
  field_simp
  linear_combination h2

theorem eval_atOne_rot (ζ : ℂ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (y : Idx m₁ m₂ m₃ → ℂ) :
    eval y (atOne (rot ζ F)) = eval (fun o => Option.elim o ζ y) F := by
  rw [atOne, eval_aeval', rot, eval_aeval']
  refine congrArg (fun p => eval p F) (funext fun o => ?_)
  rcases o with _ | a
  · simp
  · simp

/-- **the phase at a grid point** -/
theorem phaseVal_grid (T : Trio m₁ m₂ m₃) (Q d : ℕ) (hd : 0 < d) (hdQ : d ∣ Q)
    (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (j : Fin d) (x : Idx m₁ m₂ m₃ → ℤ → ℂ) (n : Fin (Q / 4)) :
    phaseVal T Q d F j x (gp Q n) =
      eval (evalArr T Q x (gp Q n)) (atOne (rot (zetaD d (kidx d hd j n)) F)) := by
  rw [phaseVal, zeta_grid Q d hd hdQ, eval_atOne_rot]

theorem kidx_injective (d : ℕ) (hd : 0 < d) (j : Fin d) :
    Function.Injective fun r : Fin d => kidx d hd j r := by
  intro r r' h
  have h1 : ((j : ℕ) + 1 + r) % d = ((j : ℕ) + 1 + r') % d := by
    have := congrArg Fin.val h
    simp only [kidx] at this
    rw [show (j : ℕ) + 1 + r = (j : ℕ) + r + 1 by ring, show (j : ℕ) + 1 + r' = (j : ℕ) + r' + 1 by ring]
    exact this
  have h2 : (r : ℕ) ≡ r' [MOD d] := Nat.ModEq.add_left_cancel' _ h1
  exact Fin.ext (by rw [Nat.ModEq, Nat.mod_eq_of_lt r.2, Nat.mod_eq_of_lt r'.2] at h2; exact h2)

/-- **`R/d` grid points in each phase** -/
theorem card_kidx (d M : ℕ) (hd : 0 < d) (j k0 : Fin d) :
    (Finset.univ.filter (fun n : Fin (M * d) => kidx d hd j n = k0)).card = M := by
  classical
  rw [Finset.card_filter]
  rw [← Fintype.sum_equiv finProdFinEquiv (fun x => if kidx d hd j (finProdFinEquiv x) = k0 then 1 else 0)
    _ (fun x => rfl)]
  have hk : ∀ x : Fin M × Fin d, kidx d hd j (finProdFinEquiv x : ℕ) = kidx d hd j x.2 := by
    intro x
    ext
    simp only [kidx, finProdFinEquiv_apply_val]
    rw [show (j : ℕ) + ((x.2 : ℕ) + d * x.1) + 1 = (j : ℕ) + x.2 + 1 + d * x.1 by ring,
      Nat.add_mul_mod_self_left]
  simp only [hk, Fintype.sum_prod_type]
  have hb : Function.Bijective fun r : Fin d => kidx d hd j r :=
    (Finite.injective_iff_bijective).mp (kidx_injective d hd j)
  have hin : ∑ r : Fin d, (if kidx d hd j r = k0 then 1 else 0) = 1 := by
    rw [Function.Bijective.sum_comp hb (fun s => if s = k0 then 1 else 0)]
    simp
  simp [hin]

end Circle.QE2
