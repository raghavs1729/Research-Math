import P.Grid.LineDot
import P.Grid.Triple
import P.Grid.GenericMax
import P.Grid.Coef
import P.Circle.LineStatements

/-!
# Grid/OverlapPair — the paired derivative identity behind (6) (gradientoverlap.md l.213–224)

`GoodAt`: at every run frequency, the denominators of the response do not vanish at the grid data,
the local test has maximal rank there, and the line property holds along every admissible curve
off finitely many points (the generic conditions; their genericity is a separate step).

`pair_identity`: for distinct lists `i, j ≠ C`, a direction `w ∈ W_i` and `v ∈ V_j`,
`Σ_{t∈Ω} H x_C w v + Σ_{s∈S} h_s r_C(s) ṙ_i(s) v(s) = 0`, where `ṙ_i` is the derivative of the line
coordinate along `w`. Proof: first-order lifts, `G = Σ_b (Ẏ_i^{f_b} Y_C^{g_b} − Ẏ_C^{f_b} Y_i^{g_b})`
equals `w x_C H` on `Ω` and `h_s r_C ṙ_i` on `S` (`tripleDot`, `line_dot`, separation), and lies in
`V_{X_i + X_C}`, so its pairing with `V_j` over the grid vanishes.
-/

open Finset Matrix Module Pointwise

noncomputable section

namespace Circle.Grid

section Prep
/-!
# Grid/OverlapPrep — ingredients of the overlap identity (B2.11)

* `cross_comp`: from `ẏ × r + (μ r) × ṙ = 0` and `ṙ_C = 0`: `ẏ_i (ν r_C) − ẏ_C (ν r_i) = ν μ r_C ṙ_i`
  for `i ≠ C` (the computation `G(s) = h_s r_C(s) ṙ_i(s)` of gradientoverlap.md l.213–216).
* `grad_eq_zero`: `∂_a F_l = 0` for `a` outside list `l` (separation, `SeparatedResponse.local_vars`).
* `rdot_two`: `ṙ_C = 0` when the direction vanishes on list `C`.
* `digitsOf_eq`: inverse transform `digitsOf` is `coefL`.
-/

variable {m₁ m₂ m₃ : ℕ}

theorem cross_comp (r rd yd : Fin 3 → ℂ) (μ ν : ℂ) (i : Fin 3) (hi : i ≠ 2) (hrd : rd 2 = 0)
    (hline : yd ⨯₃ r + (μ • r) ⨯₃ rd = 0) :
    yd i * (ν * r 2) - yd 2 * (ν * r i) = ν * μ * r 2 * rd i := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hi ⊢
  · have h := congrFun hline 1
    simp [cross_apply, hrd] at h
    linear_combination (-ν) * h
  · have h := congrFun hline 0
    simp [cross_apply, hrd] at h
    linear_combination ν * h
  · exact absurd rfl hi

theorem grad_eq_zero (Rsp : SeparatedResponse m₁ m₂ m₃) (l : Fin 3) (v : Idx m₁ m₂ m₃ → ℂ)
    (a : Idx m₁ m₂ m₃) (ha : listOf a ≠ l) : Rsp.grad l v a = 0 := by
  have hnv : ∀ p : MvPolynomial (Idx m₁ m₂ m₃) ℂ,
      (∀ c ∈ p.support, ∀ b, c b ≠ 0 → listOf b = l) → a ∉ p.vars := by
    intro p hp hmem
    obtain ⟨c, hc, hac⟩ := (MvPolynomial.mem_vars_iff_mem_support a).1 hmem
    exact ha (hp c hc a (Finsupp.mem_support_iff.1 hac))
  have h1 := hnv (Rsp.num l) fun c hc => Rsp.local_vars l c (Finset.mem_union_left _ hc)
  have h2 := hnv (Rsp.den l) fun c hc => Rsp.local_vars l c (Finset.mem_union_right _ hc)
  simp [SeparatedResponse.grad, MvPolynomial.pderiv_eq_zero_of_notMem_vars h1,
    MvPolynomial.pderiv_eq_zero_of_notMem_vars h2]

theorem rdot_two (Rsp : SeparatedResponse m₁ m₂ m₃) (v vd pd : Idx m₁ m₂ m₃ → ℂ)
    (hvd : ∀ a, listOf a = 2 → vd a = 0) (hpd : ∀ a, listOf a = 2 → pd a = 0) :
    rdot Rsp v vd pd 2 = 0 := by
  simp only [rdot]
  have h1 : listSum 2 pd = 0 := by
    simp only [listSum, LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_eq_zero fun a ha => hpd a (Finset.mem_filter.1 ha).2
  rw [h1, zero_add]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : listOf a = 2
  · rw [hvd a ha, mul_zero]
  · rw [grad_eq_zero Rsp 2 v a ha, zero_mul]

variable (Q : ℕ) [NeZero Q]

theorem zeta_inv_pow (s u : ZMod Q) :
    (zeta Q)⁻¹ ^ (s.val * u.val) = zeta Q ^ (s.val * (-u).val) := by
  have h : zeta Q ^ (s.val * u.val) * zeta Q ^ (s.val * (-u).val) = 1 := by
    rw [← pow_add, ← pow_zero (zeta Q)]
    apply zeta_pow_eq_of_cast
    push_cast
    simp only [ZMod.natCast_zmod_val]
    ring
  rw [inv_pow]
  exact inv_eq_of_mul_eq_one_right h

theorem digitsOf_eq (x : ZMod Q → ℂ) (u : ZMod Q) : Circle.digitsOf Q x u = coefL Q u x := by
  simp only [Circle.digitsOf, coefL, LinearMap.coe_mk, AddHom.coe_mk, zeta_inv_pow]

theorem transformOf_coef {X0 : Finset (ZMod Q)} {x : ZMod Q → ℂ} (hx : x ∈ Vspace Q X0) :
    transformOf Q (fun u => coefL Q u x) = x := by
  conv_rhs => rw [(eq_sum_coef Q X0 hx).1]
  funext s
  simp [transformOf, Finset.sum_apply, chi]

end Prep

variable {m₁ m₂ m₃ : ℕ} (Q : ℕ) [NeZero Q]

theorem gridV_eq (MM : MatchedMinimum m₁ m₂ m₃) (a : Fin 3 → ZMod Q → ℂ) (s : ZMod Q) :
    gridV MM Q a s = Vz MM.T Q a (ell Q s) := by
  funext u
  rcases u with i | j | k <;> simp [gridV, assemble, vData, Vz, repsOf, listOf, zeta_pow_val_intCast]

theorem gridP_eq (MM : MatchedMinimum m₁ m₂ m₃) (a : Fin 3 → ZMod Q → ℂ) (s : ZMod Q) :
    gridP MM Q a s = Pz MM.T Q a (ell Q s) := by
  funext u
  rcases u with i | j | k <;>
    simp [gridP, assemble, Pz, repsOf, listOf, zeta_pow_val_intCast, Trio.startOf]

/-- the generic conditions at the grid data -/
def GoodAt (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (R : ℕ)
    (a : Fin 3 → ZMod Q → ℂ) : Prop :=
  ∀ s ∈ Srun Q R,
    (∀ l, MvPolynomial.eval (Vz MM.T Q a (ell Q s)) (Rsp.den l) ≠ 0) ∧
    (∀ v' ∈ zeroSum, ∀ p', (Btest MM.T v' p').rank ≤
      (Btest MM.T (Vz MM.T Q a (ell Q s)) (Pz MM.T Q a (ell Q s))).rank) ∧
    ∀ ad : Fin 3 → ZMod Q → ℂ, (∀ l u, u ∉ digits MM Q l → ad l u = 0) →
      (∀ l, transformOf Q (ad l) s = 0) → ∃ bad : Finset ℂ, ∀ t ∉ bad,
        LineAt Rsp MM.T (Vz MM.T Q a (ell Q s) + t • Vz MM.T Q ad (ell Q s))
          (Pz MM.T Q a (ell Q s) + t • Pz MM.T Q ad (ell Q s))

theorem Vz_zero (T : Trio m₁ m₂ m₃) (z : ℂ) : Vz T Q (fun _ _ => 0) z = 0 := by
  funext u; simp [Vz]

theorem Pz_zero (T : Trio m₁ m₂ m₃) (z : ℂ) : Pz T Q (fun _ _ => 0) z = 0 := by
  funext u; simp [Pz]

theorem Btest_zero (T : Trio m₁ m₂ m₃) : Btest T 0 0 = 0 := by
  ext v w; simp [Btest, contract]

theorem transformOf_mem_Vspace {X0 : Finset (ZMod Q)} (g : ZMod Q → ℂ) (hg : ∀ u ∉ X0, g u = 0) :
    transformOf Q g ∈ Vspace Q X0 := by
  have : transformOf Q g = ∑ u, g u • chi Q u := by
    funext s; simp [transformOf, Finset.sum_apply, chi]
  rw [this]
  refine Submodule.sum_mem _ fun u _ => ?_
  by_cases hu : u ∈ X0
  · exact Submodule.smul_mem _ _ (chi_mem_Vspace Q X0 u hu)
  · rw [hg u hu, zero_smul]; exact Submodule.zero_mem _

theorem listSum_Vz_ext (MM : MatchedMinimum m₁ m₂ m₃) {Y : Fin 3 → ZMod Q → ℂ}
    (hY : ∀ l, Y l ∈ Vspace Q (digits MM Q l)) (l : Fin 3) (s : ZMod Q) :
    uvec (Vz MM.T Q (fun l u => coefL Q u (Y l)) (ell Q s)) l = Y l s := by
  rw [uvec_apply]
  have := listSum_Vz Q MM (fun l u => coefL Q u (Y l))
    (fun l u hu => (eq_sum_coef Q _ (hY l)).2 u hu) l s
  rw [show (∑ v ∈ Finset.univ.filter (fun v => listOf v = l),
      Vz MM.T Q (fun l u => coefL Q u (Y l)) (ell Q s) v) =
      listSum l (Vz MM.T Q (fun l u => coefL Q u (Y l)) (ell Q s)) from rfl, this]
  have h := congrFun (transformOf_coef Q (hY l)) s
  simpa [transformOf] using h

/-- **the paired derivative identity** -/
theorem pair_identity (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (R : ℕ)
    (x : Fin 3 → ZMod Q → ℂ) (hxW : ∀ l, x l ∈ Wspace Q (digits MM Q l) R)
    (hbig : ∀ l, R < (digits MM Q l).card)
    (hsys : ∀ i, ∀ w ∈ Wspace Q (digits MM Q i) R, ∀ t : ℂ,
      (sysMat Q R (digits MM Q) x + t • pertMat Q R (digits MM Q) i w).rank ≤
        (sysMat Q R (digits MM Q) x).rank)
    (hgood : GoodAt Q MM Rsp R (fun l u => coefL Q u (x l)))
    (u : ZMod Q → (ZMod Q → ℂ) →ₗ[ℂ] ℂ)
    (hu : ∀ s ∈ Srun Q R, ∀ f ∈ multipliers Q R (digits MM Q) x, ∀ l Y,
      IsExt Q R (digits MM Q) x l f Y →
        Y s = rco Rsp (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s))
          (Pz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) l * u s f)
    {nb : ℕ} (fb gb : Fin nb → ZMod Q → ℂ) (hf : ∀ b, fb b ∈ multipliers Q R (digits MM Q) x)
    (hg : ∀ b, gb b ∈ multipliers Q R (digits MM Q) x)
    {i j : Fin 3} (hij : i ≠ j) (hi2 : i ≠ 2) (hj2 : j ≠ 2)
    (ad : ZMod Q → ℂ) (had : ∀ u ∉ digits MM Q i, ad u = 0)
    (hadW : ∀ s ∈ Srun Q R, transformOf Q ad s = 0)
    (v : ZMod Q → ℂ) (hv : v ∈ Vspace Q (digits MM Q j)) :
    ∑ t : Omega Q R, (∑ b, fb b t * gb b t) * x 2 t * transformOf Q ad t * v t +
      ∑ s ∈ Finset.univ.filter (fun s => s ∈ Srun Q R),
        (∑ b, u s (fb b) * u s (gb b)) *
          rco Rsp (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s))
            (Pz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) 2 *
          rdot Rsp (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s))
            (Vz MM.T Q (fun l => if l = i then ad else fun _ => 0) (ell Q s))
            (Pz MM.T Q (fun l => if l = i then ad else fun _ => 0) (ell Q s)) i * v s = 0 := by
  classical
  set X0 := digits MM Q
  set a : Fin 3 → ZMod Q → ℂ := fun l u => coefL Q u (x l)
  set adF : Fin 3 → ZMod Q → ℂ := fun l => if l = i then ad else fun _ => 0
  set w := transformOf Q ad
  have hR := small_of_big Q R X0 (digits_avoid MM Q) hbig
  have hwV : w ∈ Vspace Q (X0 i) := transformOf_mem_Vspace Q ad had
  have hwW : w ∈ Wspace Q (X0 i) R := ⟨hwV, fun s hs => hadW s hs⟩
  have ha : ∀ l u, u ∉ X0 l → a l u = 0 := fun l u hu => (eq_sum_coef Q _ (hxW l).1).2 u hu
  have hatr : ∀ l, transformOf Q (a l) = x l := fun l => transformOf_coef Q (hxW l).1
  have hadF : ∀ l u, u ∉ X0 l → adF l u = 0 := by
    intro l u hu; by_cases hl : l = i
    · subst hl; simp [adF, had u hu]
    · simp [adF, hl]
  have hadtr : ∀ l, transformOf Q (adF l) = if l = i then w else 0 := by
    intro l; by_cases hl : l = i
    · simp [adF, hl, w]
    · funext t; simp [adF, hl, transformOf]
  have hadS : ∀ s ∈ Srun Q R, ∀ l, transformOf Q (adF l) s = 0 := by
    intro s hs l; rw [hadtr]; split_ifs
    · exact hadW s hs
    · rfl
  -- lifts
  choose fd Yd hYd hYe using fun b => exists_tangent Q R X0 x hR i w (hsys i w hwW) (hf b)
  set G : ZMod Q → ℂ := ∑ b, (Yd b i * extOf Q R X0 x 2 (gb b) - Yd b 2 * extOf Q R X0 x i (gb b))
  have hGapp : ∀ t, G t = ∑ b, (Yd b i t * extOf Q R X0 x 2 (gb b) t - Yd b 2 t * extOf Q R X0 x i (gb b) t) := by
    intro t; simp [G, Finset.sum_apply]
  have hGV : G ∈ Vspace Q (X0 i + X0 2) := by
    refine Submodule.sum_mem _ fun b _ => sub_mem ?_ ?_
    · exact Vspace_mul_mem Q _ _ _ _ (hYd b i) (extOf_spec Q R X0 x (hg b) 2).1
    · rw [add_comm (X0 i) (X0 2)]
      exact Vspace_mul_mem Q _ _ _ _ (hYd b 2) (extOf_spec Q R X0 x (hg b) i).1
  have h2i : (2 : Fin 3) ≠ i := Ne.symm hi2
  have hGΩ : ∀ t ∈ Omega Q R, G t = (∑ b, fb b t * gb b t) * x 2 t * w t := by
    intro t ht
    rw [hGapp, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hYe b i t ht, hYe b 2 t ht, (extOf_spec Q R X0 x (hg b) i).2 t ht,
      (extOf_spec Q R X0 x (hg b) 2).2 t ht, if_true, h2i, if_false, add_zero]
    ring
  -- on the run
  have hGS : ∀ s ∈ Srun Q R, G s = (∑ b, u s (fb b) * u s (gb b)) *
      rco Rsp (Vz MM.T Q a (ell Q s)) (Pz MM.T Q a (ell Q s)) 2 *
      rdot Rsp (Vz MM.T Q a (ell Q s)) (Vz MM.T Q adF (ell Q s)) (Pz MM.T Q adF (ell Q s)) i := by
    intro s hs
    obtain ⟨hden, hmax, hline⟩ := hgood s hs
    obtain ⟨bad, hbad⟩ := hline adF hadF (hadS s hs)
    set r := rco Rsp (Vz MM.T Q a (ell Q s)) (Pz MM.T Q a (ell Q s))
    set rd := rdot Rsp (Vz MM.T Q a (ell Q s)) (Vz MM.T Q adF (ell Q s)) (Pz MM.T Q adF (ell Q s))
    have hzs : ∀ (g : Fin 3 → ZMod Q → ℂ), (∀ l u, u ∉ X0 l → g l u = 0) →
        (∀ l, transformOf Q (g l) s = 0) → Vz MM.T Q g (ell Q s) ∈ zeroSum := by
      intro g hg0 h0
      simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker]
      intro l; rw [listSum_Vz Q MM g hg0 l s]; exact h0 l
    have hVd : Vz MM.T Q adF (ell Q s) ∈ zeroSum := hzs adF hadF (hadS s hs)
    have hV : Vz MM.T Q a (ell Q s) ∈ zeroSum := hzs a ha fun l => by
      rw [hatr]; exact (hxW l).2 s hs
    have hrd2 : rd 2 = 0 := by
      apply rdot_two
      · intro c hc
        rcases c with c | c | c <;> simp [listOf] at hc
        simp [Vz, adF, h2i, listOf]
      · intro c hc
        rcases c with c | c | c <;> simp [listOf] at hc
        simp [Pz, adF, h2i, listOf]
    rw [hGapp, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    set cb : Fin 3 → ZMod Q → ℂ := fun l u => coefL Q u (extOf Q R X0 x l (fb b))
    set cdb : Fin 3 → ZMod Q → ℂ := fun l u => coefL Q u (Yd b l)
    have hEV : ∀ (h : ZMod Q → ℂ), h ∈ multipliers Q R X0 x → ∀ l, extOf Q R X0 x l h ∈ Vspace Q (X0 l) :=
      fun h hh l => (extOf_spec Q R X0 x hh l).1
    have hcb : ∀ l u, u ∉ X0 l → cb l u = 0 := fun l u hu =>
      (eq_sum_coef Q _ (hEV _ (hf b) l)).2 u hu
    have hcdb : ∀ l u, u ∉ X0 l → cdb l u = 0 := fun l u hu => (eq_sum_coef Q _ (hYd b l)).2 u hu
    have hcbtr : ∀ l, transformOf Q (cb l) = extOf Q R X0 x l (fb b) := fun l =>
      transformOf_coef Q (hEV _ (hf b) l)
    have hcdbtr : ∀ l, transformOf Q (cdb l) = Yd b l := fun l => transformOf_coef Q (hYd b l)
    -- `B y = 0`
    have hy0 := tripleDot Q MM R a (fun _ _ => 0) cb cb (fb b) (fb b) ha (fun _ _ _ => rfl) hcb hcb
      (fun l s hs => by rw [hatr]; exact (hxW l).2 s hs)
      (fun l s _ => by simp [transformOf])
      (fun l t ht => by rw [hcbtr, hatr]; exact (extOf_spec Q R X0 x (hf b) l).2 t ht)
      (fun l t ht => by
        rw [hcbtr, hatr, (extOf_spec Q R X0 x (hf b) l).2 t ht]; simp [transformOf])
      s hs
    rw [Vz_zero, Pz_zero] at hy0
    have hcz : contract (MM.T.Sexp (F := ℂ)) (0 : Idx m₁ m₂ m₃ → ℂ) + contract Jform 0 = 0 := by
      have := Btest_zero (T := MM.T); simpa [Btest] using this
    rw [hcz, Matrix.zero_mulVec, add_zero] at hy0
    -- first order
    have hy1 := tripleDot Q MM R a adF cb cdb (fb b) (fd b) ha hadF hcb hcdb
      (fun l s hs => by rw [hatr]; exact (hxW l).2 s hs)
      (fun l s hs => hadS s hs l)
      (fun l t ht => by rw [hcbtr, hatr]; exact (extOf_spec Q R X0 x (hf b) l).2 t ht)
      (fun l t ht => by
        rw [hcdbtr, hatr, hadtr, hYe b l t ht]
        by_cases hl : l = i
        · simp [hl, w]
        · simp [hl])
      s hs
    -- normalization
    have huy : uvec (Vz MM.T Q cb (ell Q s)) = u s (fb b) • r := by
      funext l
      rw [listSum_Vz_ext Q MM (hEV _ (hf b)) l s, Pi.smul_apply, smul_eq_mul,
        hu s hs (fb b) (hf b) l _ (extOf_spec Q R X0 x (hf b) l), mul_comm]
    have hld := line_dot Rsp MM.T _ _ _ _ hVd hV hmax bad hbad hden _ _ hy0 hy1
      (by rw [huy, LinearMap.map_smul, LinearMap.smul_apply, cross_self, smul_zero])
    rw [huy] at hld
    have hcc := cross_comp r rd (uvec (Vz MM.T Q cdb (ell Q s))) (u s (fb b)) (u s (gb b)) i hi2
      hrd2 hld
    have hg2 := hu s hs (gb b) (hg b) 2 _ (extOf_spec Q R X0 x (hg b) 2)
    have hgi := hu s hs (gb b) (hg b) i _ (extOf_spec Q R X0 x (hg b) i)
    rw [listSum_Vz_ext Q MM (hYd b) i s, listSum_Vz_ext Q MM (hYd b) 2 s] at hcc
    rw [hg2, hgi]
    change Yd b i s * (r 2 * u s (gb b)) - Yd b 2 s * (r i * u s (gb b)) = _
    linear_combination hcc
  -- the pairing over the whole grid
  have h0 : (0 : ZMod Q) ∉ X0 i + X0 2 + X0 j := by
    intro h
    obtain ⟨uv, huv, w', hw', e⟩ := Finset.mem_add.1 h
    obtain ⟨u', hu', v', hv', rfl⟩ := Finset.mem_add.1 huv
    exact avoid_perm Q X0 (digits_avoid MM Q) i 2 j (Ne.symm h2i) (Ne.symm hj2) hij
      u' hu' v' hv' w' hw' e
  have hsum := sum_Vspace_eq_zero Q _ h0 (G * v) (Vspace_mul_mem Q _ _ _ _ hGV hv)
  rw [← Fintype.sum_subtype_add_sum_subtype (fun t => t ∈ Omega Q R)] at hsum
  rw [← hsum]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Pi.mul_apply, hGΩ t.1 t.2]
  · rw [Finset.sum_subtype (Finset.univ.filter fun s => s ∈ Srun Q R)
      (p := fun t => ¬ t ∈ Omega Q R) (fun t => by simp [Omega])]
    refine Finset.sum_congr rfl fun t _ => ?_
    have : t.1 ∈ Srun Q R := by simpa [Omega] using t.2
    simp only [Pi.mul_apply, hGS t.1 this]

end Circle.Grid
