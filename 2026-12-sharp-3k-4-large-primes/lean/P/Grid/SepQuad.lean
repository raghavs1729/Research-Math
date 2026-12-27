import P.Grid.SepLine

/-!
# Grid/SepQuad — the quadratic identity at an active frequency (steps S3–S4 of the separation)

w1-rank.tex, Lemma `lem:quad` and the proof of Lemma `lem:separation` (gradientoverlap.md
l.152–166). Let `i, j, k` be the three lists, and move the input only on list `k`, in a direction
`ẋ_k = transform(ȧ) ∈ W_k`. For a multiplier `f` with first-order lift `(ḟ, Ẏ)`, the function
`Ẏ_i Y_j − Ẏ_j Y_i` lies in `V_{X_i + X_j}` and vanishes on `Ω` (there `Y_l = f x_l`, `Ẏ_l = ḟ x_l`
for `l ≠ k`), so it vanishes on the whole grid. At a run frequency `s` where `Y^f(s) = μ r(s) ≠ 0`
(active), the first-order line relation `Ẏ × r + μ r × ṙ = 0` (`gline_dot`) then gives
`r_i ṙ_j = r_j ṙ_i` (`quad_at`), for any rational response with the line property (`gGoodAt`); no
separation is assumed.
-/

open Finset Matrix Module Pointwise

noncomputable section

namespace Circle.Grid

variable {m₁ m₂ m₃ : ℕ}

theorem cross_quad (yd r rd : Fin 3 → ℂ) (μ : ℂ) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (hline : yd ⨯₃ r + (μ • r) ⨯₃ rd = 0)
    (hq : yd i * (μ * r j) - yd j * (μ * r i) = 0) (hμ : μ ≠ 0) : r i * rd j = r j * rd i := by
  have h := congrFun hline k
  have key : μ ^ 2 * (r i * rd j - r j * rd i) = 0 := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ne_eq,
        not_true_eq_false] at hij hjk hik hq ⊢ <;>
      simp [cross_apply] at h <;>
      first
        | linear_combination μ * h - hq
        | linear_combination -μ * h - hq
  have := (mul_eq_zero.1 key).resolve_left (pow_ne_zero 2 hμ)
  linear_combination this

theorem grdot_other (Rsp : GResp m₁ m₂ m₃) (v vd pd : Idx m₁ m₂ m₃ → ℂ) {k l : Fin 3} (hl : l ≠ k)
    (hpd : ∀ a, listOf a ≠ k → pd a = 0) :
    grdot Rsp v vd pd l = ∑ a, Rsp.grad l v a * vd a := by
  simp only [grdot]
  have h1 : listSum l pd = 0 := by
    simp only [listSum, LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_eq_zero fun a ha => hpd a (by rw [(Finset.mem_filter.1 ha).2]; exact hl)
  rw [h1, zero_add]

variable (Q : ℕ) [NeZero Q]

/-- **the quadratic identity at an active frequency** (no separation assumed) -/
theorem quad_at (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : GResp m₁ m₂ m₃) (R : ℕ)
    (x : Fin 3 → ZMod Q → ℂ) (hxW : ∀ l, x l ∈ Wspace Q (digits MM Q l) R)
    (hbig : ∀ l, R < (digits MM Q l).card)
    (hsys : ∀ i, ∀ w ∈ Wspace Q (digits MM Q i) R, ∀ t : ℂ,
      (sysMat Q R (digits MM Q) x + t • pertMat Q R (digits MM Q) i w).rank ≤
        (sysMat Q R (digits MM Q) x).rank)
    (hgood : gGoodAt Q MM Rsp R (fun l u => coefL Q u (x l)))
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ad : ZMod Q → ℂ) (had : ∀ u ∉ digits MM Q k, ad u = 0)
    (hadW : ∀ s ∈ Srun Q R, transformOf Q ad s = 0)
    {s : ZMod Q} (hs : s ∈ Srun Q R) {f : ZMod Q → ℂ} (hf : f ∈ multipliers Q R (digits MM Q) x)
    (hact : ∃ l, extOf Q R (digits MM Q) x l f s ≠ 0) :
    grco Rsp (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s))
        (Pz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) i *
      grdot Rsp (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s))
        (Vz MM.T Q (fun l => if l = k then ad else fun _ => 0) (ell Q s))
        (Pz MM.T Q (fun l => if l = k then ad else fun _ => 0) (ell Q s)) j =
    grco Rsp (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s))
        (Pz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s)) j *
      grdot Rsp (Vz MM.T Q (fun l u => coefL Q u (x l)) (ell Q s))
        (Vz MM.T Q (fun l => if l = k then ad else fun _ => 0) (ell Q s))
        (Pz MM.T Q (fun l => if l = k then ad else fun _ => 0) (ell Q s)) i := by
  classical
  set X0 := digits MM Q
  set a : Fin 3 → ZMod Q → ℂ := fun l u => coefL Q u (x l)
  set adF : Fin 3 → ZMod Q → ℂ := fun l => if l = k then ad else fun _ => 0
  set w := transformOf Q ad
  have hR := small_of_big Q R X0 (digits_avoid MM Q) hbig
  have hwV : w ∈ Vspace Q (X0 k) := transformOf_mem_Vspace Q ad had
  have hwW : w ∈ Wspace Q (X0 k) R := ⟨hwV, fun s hs => hadW s hs⟩
  have ha : ∀ l u, u ∉ X0 l → a l u = 0 := fun l u hu => (eq_sum_coef Q _ (hxW l).1).2 u hu
  have hatr : ∀ l, transformOf Q (a l) = x l := fun l => transformOf_coef Q (hxW l).1
  have hadF : ∀ l u, u ∉ X0 l → adF l u = 0 := by
    intro l u hu; by_cases hl : l = k
    · subst hl; simp [adF, had u hu]
    · simp [adF, hl]
  have hadtr : ∀ l, transformOf Q (adF l) = if l = k then w else 0 := by
    intro l; by_cases hl : l = k
    · simp [adF, hl, w]
    · funext t; simp [adF, hl, transformOf]
  have hadS : ∀ s ∈ Srun Q R, ∀ l, transformOf Q (adF l) s = 0 := by
    intro s hs l; rw [hadtr]; split_ifs
    · exact hadW s hs
    · rfl
  -- the line at `s`
  obtain ⟨μ, hμ⟩ := gext_on_line Q MM Rsp R x hxW hgood hs hf
  have hμ0 : μ ≠ 0 := by
    obtain ⟨l, hl⟩ := hact
    intro h0; apply hl; rw [hμ l, h0, zero_mul]
  -- the lift
  obtain ⟨fd, Yd, hYd, hYe⟩ := exists_tangent Q R X0 x hR k w (hsys k w hwW) hf
  set G : ZMod Q → ℂ := Yd i * extOf Q R X0 x j f - Yd j * extOf Q R X0 x i f
  have hGV : G ∈ Vspace Q (X0 i + X0 j) := by
    refine sub_mem ?_ ?_
    · exact Vspace_mul_mem Q _ _ _ _ (hYd i) (extOf_spec Q R X0 x hf j).1
    · have := Vspace_mul_mem Q _ _ _ _ (hYd j) (extOf_spec Q R X0 x hf i).1
      rwa [add_comm] at this
  have hG0 : G = 0 := by
    refine eq_zero_of_mem_pair Q R X0 (digits_avoid MM Q) hbig hij hjk hik G hGV fun t ht => ?_
    simp only [G, Pi.sub_apply, Pi.mul_apply, hYe i t ht, hYe j t ht,
      (extOf_spec Q R X0 x hf i).2 t ht, (extOf_spec Q R X0 x hf j).2 t ht, if_neg hik,
      if_neg hjk, add_zero]
    ring
  have hGs : Yd i s * extOf Q R X0 x j f s - Yd j s * extOf Q R X0 x i f s = 0 := by
    have := congrFun hG0 s
    simpa [G] using this
  -- the first-order line relation at `s`
  obtain ⟨hden, hmax, hline⟩ := hgood s hs
  obtain ⟨bad, hbad⟩ := hline adF hadF (hadS s hs)
  set r := grco Rsp (Vz MM.T Q a (ell Q s)) (Pz MM.T Q a (ell Q s))
  set rd := grdot Rsp (Vz MM.T Q a (ell Q s)) (Vz MM.T Q adF (ell Q s)) (Pz MM.T Q adF (ell Q s))
  have hzs : ∀ (g : Fin 3 → ZMod Q → ℂ), (∀ l u, u ∉ X0 l → g l u = 0) →
      (∀ l, transformOf Q (g l) s = 0) → Vz MM.T Q g (ell Q s) ∈ zeroSum := by
    intro g hg0 h0
    simp only [zeroSum, Submodule.mem_iInf, LinearMap.mem_ker]
    intro l; rw [listSum_Vz Q MM g hg0 l s]; exact h0 l
  have hVd : Vz MM.T Q adF (ell Q s) ∈ zeroSum := hzs adF hadF (hadS s hs)
  have hV : Vz MM.T Q a (ell Q s) ∈ zeroSum := hzs a ha fun l => by
    rw [hatr]; exact (hxW l).2 s hs
  set cb : Fin 3 → ZMod Q → ℂ := fun l u => coefL Q u (extOf Q R X0 x l f)
  set cdb : Fin 3 → ZMod Q → ℂ := fun l u => coefL Q u (Yd l)
  have hEV : ∀ l, extOf Q R X0 x l f ∈ Vspace Q (X0 l) := fun l => (extOf_spec Q R X0 x hf l).1
  have hcb : ∀ l u, u ∉ X0 l → cb l u = 0 := fun l u hu => (eq_sum_coef Q _ (hEV l)).2 u hu
  have hcdb : ∀ l u, u ∉ X0 l → cdb l u = 0 := fun l u hu => (eq_sum_coef Q _ (hYd l)).2 u hu
  have hcbtr : ∀ l, transformOf Q (cb l) = extOf Q R X0 x l f := fun l => transformOf_coef Q (hEV l)
  have hcdbtr : ∀ l, transformOf Q (cdb l) = Yd l := fun l => transformOf_coef Q (hYd l)
  have hy0 := tripleDot Q MM R a (fun _ _ => 0) cb cb f f ha (fun _ _ _ => rfl) hcb hcb
    (fun l s hs => by rw [hatr]; exact (hxW l).2 s hs)
    (fun l s _ => by simp [transformOf])
    (fun l t ht => by rw [hcbtr, hatr]; exact (extOf_spec Q R X0 x hf l).2 t ht)
    (fun l t ht => by
      rw [hcbtr, hatr, (extOf_spec Q R X0 x hf l).2 t ht]; simp [transformOf])
    s hs
  rw [Vz_zero, Pz_zero] at hy0
  have hcz : contract (MM.T.Sexp (F := ℂ)) (0 : Idx m₁ m₂ m₃ → ℂ) + contract Jform 0 = 0 := by
    have := Btest_zero (T := MM.T); simpa [Btest] using this
  rw [hcz, Matrix.zero_mulVec, add_zero] at hy0
  have hy1 := tripleDot Q MM R a adF cb cdb f fd ha hadF hcb hcdb
    (fun l s hs => by rw [hatr]; exact (hxW l).2 s hs)
    (fun l s hs => hadS s hs l)
    (fun l t ht => by rw [hcbtr, hatr]; exact (extOf_spec Q R X0 x hf l).2 t ht)
    (fun l t ht => by
      rw [hcdbtr, hatr, hadtr, hYe l t ht]
      by_cases hl : l = k
      · simp [hl, w]
      · simp [hl])
    s hs
  have huy : uvec (Vz MM.T Q cb (ell Q s)) = μ • r := by
    funext l
    rw [listSum_Vz_ext Q MM hEV l s, Pi.smul_apply, smul_eq_mul, hμ l]
  have hld := gline_dot Rsp MM.T _ _ _ _ hVd hV hmax bad hbad hden _ _ hy0 hy1
    (by rw [huy, LinearMap.map_smul, LinearMap.smul_apply, cross_self, smul_zero])
  rw [huy] at hld
  have hyd : ∀ l, uvec (Vz MM.T Q cdb (ell Q s)) l = Yd l s := fun l =>
    listSum_Vz_ext Q MM hYd l s
  refine cross_quad (uvec (Vz MM.T Q cdb (ell Q s))) r rd μ hij hjk hik hld ?_ hμ0
  rw [hyd, hyd]
  rw [hμ j, hμ i] at hGs
  exact hGs

end Circle.Grid
