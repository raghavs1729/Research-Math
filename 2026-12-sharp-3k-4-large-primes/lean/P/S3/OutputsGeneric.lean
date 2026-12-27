import P.S3.OutputsSys
import P.S3.OutputsGTriple
import P.S3.OutputsGClaim2
import P.S3.OutputsGSimultaneous
import P.S3.LineGeneric

/-!
# S3/OutputsGeneric — (O) at generic inputs of `W₁ × W₂ × W₃` (w1-rank.tex, Proposition `prop:outputs`, proof)

Inputs: `c` = coefficients in a basis of each `W_l = {y ∈ V_l : y|_𝒮 = 0}` (`Circle.inputsOf`), digit vector
`gIn c l u = coefL u (x_l)`. At generic `c`:
* `dim P ≥ (4a−1)Q − C` (claim (2), `Circle.OGrid.claim2_L`, w1-rank.tex Proposition `prop:dimlower`);
* the first input does not vanish on `Ω` (`Circle.OGrid.generic_ne_zero`);
* at every `s ∈ 𝒮` the line property of `IsLineResponse` holds at the grid data `(v(s), p(s))`
  (`line_generic`: the data `(v(s), u(p(s)))` take every value in `E × ℂ³`, `Circle.OGrid.simultaneous_generic`
  = w1-rank.tex Lemma `lem:gridfacts`(d); the line property depends on `p` only through `u(p)`).
Then (`finrank_OptG_generic`) `f ↦ (Y^f_l)` (the extensions, `Circle.OGrid.evalExt`) maps `P` injectively into
`OptG`: on `Ω'`, `Y^f = f x`; on `𝒮`, `(Y^f_l(s))_l` lies in the list-sum projection of the kernel of the local
test (`Circle.OGrid.tripleInKernel'` = Lemma `lem:kerneleq`), which is the line of `(u_l(p) + F_l(v))_l`
(equation `eq:response`); and `Y^f_1 = f x_1` on `Ω` recovers `f`.
-/

open Finset Module MvPolynomial Matrix Circle Circle.OGrid

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace S3.Out

variable {m₁ m₂ m₃ : ℕ}

/-! ### `projE'` -/

section ProjE

theorem projE'_add (x y : Idx m₁ m₂ m₃ → ℂ) : projE' (x + y) = projE' x + projE' y := by
  funext v; simp only [projE', Pi.add_apply, sum_add_distrib, add_div]; ring

theorem projE'_sub (x y : Idx m₁ m₂ m₃ → ℂ) : projE' (x - y) = projE' x - projE' y := by
  funext v; simp only [projE', Pi.sub_apply, sum_sub_distrib, sub_div]; ring

theorem projE'_of_listSum (x : Idx m₁ m₂ m₃ → ℂ) (h : ∀ l, listSum l x = 0) : projE' x = x := by
  funext v
  have := h (listOf v)
  simp only [listSum, LinearMap.coe_mk, AddHom.coe_mk] at this
  simp [projE', this]

theorem listSum_projE' (x : Idx m₁ m₂ m₃ → ℂ) (l : Fin 3)
    (hl : (univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = l).Nonempty) : listSum l (projE' x) = 0 := by
  simp only [listSum, LinearMap.coe_mk, AddHom.coe_mk, projE']
  have hc : ((univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = l).card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 hl).ne'
  rw [sum_sub_distrib]
  have : ∀ v ∈ (univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = l),
      (∑ w ∈ univ.filter (fun w => listOf w = listOf v), x w) /
        ((univ.filter fun w : Idx m₁ m₂ m₃ => listOf w = listOf v).card : ℂ) =
      (∑ w ∈ univ.filter (fun w => listOf w = l), x w) /
        ((univ.filter fun w : Idx m₁ m₂ m₃ => listOf w = l).card : ℂ) := fun v hv => by
    rw [(mem_filter.1 hv).2]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  field_simp
  ring

end ProjE

/-! ### inputs from the spaces `W_l` -/

section Inputs

variable (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (L : ℕ)

/-- the run length `R = ⌊aQ⌋ − L` -/
abbrev RG : ℕ := ⌊MM.T.A.mass * Q⌋₊ - L

/-- the variables: basis coefficients of the three inputs -/
abbrev InV := Σ l : Fin 3, Fin (finrank ℂ (Wspace Q (digits MM Q l) (RG MM Q L)))

/-- digit vector of the inputs `inputsOf c` -/
def gIn (c : InV MM Q L → ℂ) : Fin 3 → ZMod Q → ℂ := fun l u =>
  coefL Q u (inputsOf Q (RG MM Q L) (digits MM Q) c l)

theorem gIn_poly (l : Fin 3) (u : ZMod Q) : IsPolyFun fun c => gIn MM Q L c l u := by
  refine IsPolyFun.of_eq (f := fun c => (1 / (Q : ℂ)) * ∑ s : ZMod Q, (∑ i, c ⟨l, i⟩ *
      ((Module.finBasis ℂ (Wspace Q (digits MM Q l) (RG MM Q L)) i : Wspace Q (digits MM Q l) (RG MM Q L)) :
        ZMod Q → ℂ) s) * zeta Q ^ (s.val * (-u).val)) ?_ ?_
  · exact (IsPolyFun.const _).mul (IsPolyFun.sum _ fun s _ =>
      (IsPolyFun.sum _ fun i _ => (IsPolyFun.var _).mul (IsPolyFun.const _)).mul (IsPolyFun.const _))
  · intro c
    simp only [gIn, coefL, LinearMap.coe_mk, AddHom.coe_mk, inputsOf_apply]

theorem inputs_mem (c : InV MM Q L → ℂ) (l : Fin 3) :
    inputsOf Q (RG MM Q L) (digits MM Q) c l ∈ Vspace Q (digits MM Q l) :=
  (Submodule.mem_inf.1 (inputsOf_mem Q (RG MM Q L) (digits MM Q) c l)).1

theorem gIn_supp (c : InV MM Q L → ℂ) (l : Fin 3) (u : ZMod Q) (hu : u ∉ digits MM Q l) :
    gIn MM Q L c l u = 0 :=
  (eq_sum_coef Q _ (inputs_mem MM Q L c l)).2 u hu

theorem transform_gIn (c : InV MM Q L → ℂ) (l : Fin 3) :
    transformOf Q (gIn MM Q L c l) = inputsOf Q (RG MM Q L) (digits MM Q) c l := by
  conv_rhs => rw [(eq_sum_coef Q _ (inputs_mem MM Q L c l)).1]
  funext s
  simp [transformOf, Finset.sum_apply, chi, gIn]

theorem transform_gIn_fun (c : InV MM Q L → ℂ) :
    (fun l => transformOf Q (gIn MM Q L c l)) = inputsOf Q (RG MM Q L) (digits MM Q) c :=
  funext fun l => transform_gIn MM Q L c l

theorem gIn_vanish (c : InV MM Q L → ℂ) (l : Fin 3) (s : ZMod Q) (hs : s ∈ Srun Q (RG MM Q L)) :
    transformOf Q (gIn MM Q L c l) s = 0 := by
  rw [transform_gIn]
  exact (Submodule.mem_inf.1 (inputsOf_mem Q (RG MM Q L) (digits MM Q) c l)).2 s hs

/-- the Fourier coefficients of a transform -/
theorem coefL_transformOf (a : ZMod Q → ℂ) (u : ZMod Q) : coefL Q u (transformOf Q a) = a u := by
  have h : transformOf Q a = fourierOn Q univ (fun v => a v.1) := by
    funext s
    rw [fourierOn_apply, transformOf]
    exact (Finset.sum_coe_sort univ (fun v => a v * zeta Q ^ (s.val * v.val))).symm
  rw [h, coefL_fourierOn]
  simp [OGrid.ext]

/-- every input tuple of `Π W_l` comes from coefficients -/
theorem exists_gIn (a : Fin 3 → ZMod Q → ℂ)
    (ha : ∀ l, transformOf Q (a l) ∈ Wspace Q (digits MM Q l) (RG MM Q L)) :
    ∃ c, gIn MM Q L c = a := by
  refine ⟨fun p => (Module.finBasis ℂ (Wspace Q (digits MM Q p.1) (RG MM Q L))).repr
    ⟨transformOf Q (a p.1), ha p.1⟩ p.2, ?_⟩
  funext l u
  have hx : inputsOf Q (RG MM Q L) (digits MM Q) (fun p => (Module.finBasis ℂ
      (Wspace Q (digits MM Q p.1) (RG MM Q L))).repr ⟨transformOf Q (a p.1), ha p.1⟩ p.2) l =
      transformOf Q (a l) := by
    show (((Module.finBasis ℂ (Wspace Q (digits MM Q l) (RG MM Q L))).equivFun.symm
      (fun k => (Module.finBasis ℂ (Wspace Q (digits MM Q l) (RG MM Q L))).repr
        ⟨transformOf Q (a l), ha l⟩ k) : Wspace Q (digits MM Q l) (RG MM Q L)) : ZMod Q → ℂ) = _
    rw [show (fun k => (Module.finBasis ℂ (Wspace Q (digits MM Q l) (RG MM Q L))).repr
        ⟨transformOf Q (a l), ha l⟩ k) = (Module.finBasis ℂ (Wspace Q (digits MM Q l) (RG MM Q L))).equivFun
        ⟨transformOf Q (a l), ha l⟩ from rfl, LinearEquiv.symm_apply_apply]
  rw [gIn, hx, coefL_transformOf]

end Inputs

/-! ### output sums of coefficient vectors -/

section Sums

variable (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) [NeZero Q]

theorem repsOf_eq (a : Idx m₁ m₂ m₃) : repsOf MM.T Q a = MM.T.digitsOfArc Q ![true, true, false] a := by
  rcases a with i | i | i <;> rfl

theorem zpow_eq_ell (s : ℕ) (u : ℤ) : (zeta Q ^ (s : ℤ)) ^ u = ell Q (s : ZMod Q) ^ u := by
  rw [ell_natCast_eq, zpow_natCast]

/-- the output sums of the output vector with coefficients `cY` -/
theorem yG_coef (cY : Fin 3 → ZMod Q → ℂ) (hc : ∀ l u, u ∉ digits MM Q l → cY l u = 0) (s : ℕ) (l : Fin 3) :
    yG MM.T Q (fun j => cY (listOf j.1) ((j.2 : ℤ) : ZMod Q)) s l = transformOf Q (cY l) (s : ZMod Q) := by
  have h1 : yG MM.T Q (fun j => cY (listOf j.1) ((j.2 : ℤ) : ZMod Q)) s l =
      listSum l (Vz MM.T Q cY (ell Q (s : ZMod Q))) := by
    simp only [yG, listSum, LinearMap.coe_mk, AddHom.coe_mk, Vz]
    refine sum_congr rfl fun a _ => ?_
    rw [repsOf_eq]
    rw [← Finset.sum_coe_sort (MM.T.digitsOfArc Q ![true, true, false] a)]
    refine sum_congr rfl fun u _ => ?_
    rw [zpow_eq_ell]
  rw [h1, listSum_Vz Q MM cY hc l]
  rfl

/-- `Vz` of an assembled digit vector is the assembled `vData` -/
theorem Vz_eq_vData (a : Fin 3 → ZMod Q → ℂ) (s : ZMod Q) :
    Vz MM.T Q a (ell Q s) = assemble (vData Q (fun i => arcReps Q MM.T.A true i) (a 0) s)
      (vData Q (fun i => arcReps Q MM.T.B true i) (a 1) s) (vData Q (fun i => arcReps Q MM.T.C false i) (a 2) s) := by
  funext u
  rcases u with i | j | k <;>
    simp [assemble, vData, Vz, repsOf, listOf, zeta_pow_val_intCast]

theorem listSum_Pz (a : Fin 3 → ZMod Q → ℂ) (s : ZMod Q) :
    listSum 0 (Pz MM.T Q a (ell Q s)) = pData Q MM.T.A (fun i => arcReps Q MM.T.A true i) (a 0) s ∧
    listSum 1 (Pz MM.T Q a (ell Q s)) = pData Q MM.T.B (fun i => arcReps Q MM.T.B true i) (a 1) s ∧
    listSum 2 (Pz MM.T Q a (ell Q s)) = pData Q MM.T.C (fun i => arcReps Q MM.T.C false i) (a 2) s := by
  refine ⟨?_, ?_, ?_⟩
  · rw [listSum_zero]; simp [Pz, pData, repsOf, listOf, Trio.startOf, zeta_pow_val_intCast]
  · rw [listSum_one]; simp [Pz, pData, repsOf, listOf, Trio.startOf, zeta_pow_val_intCast]
  · rw [listSum_two]; simp [Pz, pData, repsOf, listOf, Trio.startOf, zeta_pow_val_intCast]

end Sums

/-! ### the line property at generic inputs -/

section Line

/-- the line property of `IsLineResponse` at `(v, p)` -/
def LineAt (T : Trio m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (v p : Idx m₁ m₂ m₃ → ℂ) : Prop :=
  (∀ l, eval v (Rsp.den l) ≠ 0) ∧
    Submodule.map (LinearMap.pi fun l : Fin 3 => (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ))
        (LinearMap.ker (Matrix.mulVecLin (contract (T.Sexp (F := ℂ)) v + contract Jform p))) =
      Submodule.span ℂ {fun l => listSum l p + Rsp.F l v}

variable (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (L : ℕ)

/-- **the line property at the grid data, generically in the input**: from `IsLineResponse` (generic in
`(x, p) ∈ D × D`), since it depends on `p` only through `u(p)` and the data `(v(s), u(p(s)))` take every value in
`E × ℂ³` (`hsurj`) -/
theorem line_generic (hR : IsLineResponse MM.T Rsp) (s : ℕ)
    (hsurj : ∀ (w : Idx m₁ m₂ m₃ → ℂ) (ρ : Fin 3 → ℂ), (∀ l, listSum l w = 0) →
      ∃ c, vG MM.T Q (gIn MM Q L c) s = w ∧ ∀ l, listSum l (pG MM.T Q (gIn MM Q L c) s) = ρ l)
    (hE : ∀ c l, listSum l (vG MM.T Q (gIn MM Q L c) s) = 0)
    (hne : ∀ l, (univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = l).Nonempty) :
    Generically (σ := InV MM Q L) (K := ℂ) fun c =>
      LineAt MM.T Rsp (vG MM.T Q (gIn MM Q L c) s) (pG MM.T Q (gIn MM Q L c) s) := by
  obtain ⟨q, hq0, hq⟩ := hR
  obtain ⟨z₀, hz₀⟩ : ∃ z, eval z q ≠ 0 := Generically.exists ⟨q, hq0, fun z hz => hz⟩
  set x₀ : Idx m₁ m₂ m₃ → ℂ := fun a => z₀ (Sum.inl a)
  set p₀ : Idx m₁ m₂ m₃ → ℂ := fun a => z₀ (Sum.inr a)
  have hE₀ : ∀ l, listSum l (projE' x₀) = 0 := fun l => listSum_projE' x₀ l (hne l)
  obtain ⟨c₀, hv₀, hp₀⟩ := hsurj (projE' x₀) (fun l => listSum l p₀) hE₀
  set k₀ : Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃ → ℂ := fun i =>
    z₀ i - Sum.elim (vG MM.T Q (gIn MM Q L c₀) s) (pG MM.T Q (gIn MM Q L c₀) s) i
  set pt : (InV MM Q L → ℂ) → Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃ → ℂ := fun c i =>
    Sum.elim (vG MM.T Q (gIn MM Q L c) s) (pG MM.T Q (gIn MM Q L c) s) i + k₀ i
  have hpoly : IsPolyFun fun c => eval (fun i => pt c i) q := by
    refine IsPolyFun.comp q fun i => ?_
    rcases i with a | a
    · exact (vG_poly MM.T Q (gIn MM Q L) (gIn_poly MM Q L) s a).add (IsPolyFun.const _)
    · exact (pG_poly MM.T Q (gIn MM Q L) (gIn_poly MM Q L) s a).add (IsPolyFun.const _)
  have hpt₀ : (fun i => pt c₀ i) = z₀ := by
    funext i; simp only [pt, k₀]; ring
  have hc₀ : eval (fun i => pt c₀ i) q ≠ 0 := by rw [hpt₀]; exact hz₀
  refine (hpoly.generically_ne hc₀).mono fun c hc => ?_
  have hprop := hq (pt c) hc
  have hv : projE' (fun a => pt c (Sum.inl a)) = vG MM.T Q (gIn MM Q L c) s := by
    have e : (fun a => pt c (Sum.inl a)) = vG MM.T Q (gIn MM Q L c) s + (x₀ - projE' x₀) := by
      funext a; simp only [pt, k₀, Sum.elim_inl, Pi.add_apply, Pi.sub_apply, x₀, hv₀]
    rw [e, projE'_add, projE'_sub, projE'_of_listSum _ (hE c), projE'_of_listSum _ hE₀, sub_self, add_zero]
  have hp : ∀ l, listSum l (fun a => pt c (Sum.inr a)) = listSum l (pG MM.T Q (gIn MM Q L c) s) := by
    intro l
    have e : (fun a => pt c (Sum.inr a)) =
        pG MM.T Q (gIn MM Q L c) s + (p₀ - pG MM.T Q (gIn MM Q L c₀) s) := by
      funext a; simp only [pt, k₀, Sum.elim_inr, Pi.add_apply, Pi.sub_apply, p₀]
    rw [e, map_add, map_sub, hp₀ l, sub_self, add_zero]
  have hJ : contract (Jform (F := ℂ)) (fun a => pt c (Sum.inr a)) =
      contract (Jform (F := ℂ)) (pG MM.T Q (gIn MM Q L c) s) := by
    ext a b; rw [S3.contract_Jform_listSum, S3.contract_Jform_listSum]; simp only [hp]
  obtain ⟨h1, h2⟩ := hprop
  refine ⟨fun l => ?_, ?_⟩
  · have := h1 l; rwa [hv] at this
  · have e2 : (fun l => listSum l (fun a => pt c (Sum.inr a)) + Rsp.F l (vG MM.T Q (gIn MM Q L c) s)) =
        fun l => listSum l (pG MM.T Q (gIn MM Q L c) s) + Rsp.F l (vG MM.T Q (gIn MM Q L c) s) := by
      funext l; rw [hp]
    rw [hv, hJ, e2] at h2
    exact h2

end Line

/-! ### the grid data take every value (Lemma `lem:gridfacts`(d)) -/

section Surj

variable (MM : MatchedMinimum m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (L : ℕ)

/-- the per-list form of `simultaneous_generic` at one frequency -/
def SimulAt {m : ℕ} (X : ArcList m) (closed : Bool) (R : ℕ) (s : ZMod Q) : Prop :=
  ∀ (w : Fin m → ℂ) (ρ : ℂ), ∑ i, w i = 0 → ∃ a : ZMod Q → ℂ,
    (∀ u, (∀ i, u ∉ (arcReps Q X closed i).image ((↑) : ℤ → ZMod Q)) → a u = 0) ∧
    (∀ t ∈ Srun Q R, transformOf Q a t = 0) ∧
    vData Q (fun i => arcReps Q X closed i) a s = w ∧ pData Q X (fun i => arcReps Q X closed i) a s = ρ

theorem supp_of_arcReps {m : ℕ} (X : ArcList m) (closed : Bool) {a : ZMod Q → ℂ}
    (ha : ∀ u, (∀ i, u ∉ (arcReps Q X closed i).image ((↑) : ℤ → ZMod Q)) → a u = 0) (u : ZMod Q)
    (hu : u ∉ listDigits Q X closed) : a u = 0 := by
  refine ha u fun i hi => hu ?_
  rw [listDigits_eq, OGrid.digitsOf, mem_biUnion]
  exact ⟨i, mem_univ _, hi⟩

theorem transformOf_mem_Vspace (X0 : Finset (ZMod Q)) {a : ZMod Q → ℂ} (ha : ∀ u, u ∉ X0 → a u = 0) :
    transformOf Q a ∈ Vspace Q X0 := by
  refine ⟨fun v => a v.1, ?_⟩
  funext t
  rw [fourierOn_apply, transformOf]
  rw [Finset.sum_coe_sort X0 (fun v => a v * zeta Q ^ (t.val * v.val))]
  exact Finset.sum_subset (subset_univ _) fun u _ hu => by rw [ha u hu, zero_mul]

theorem surj_data (s : ℕ)
    (hA : SimulAt Q MM.T.A true (RG MM Q L) (s : ZMod Q)) (hB : SimulAt Q MM.T.B true (RG MM Q L) (s : ZMod Q))
    (hC : SimulAt Q MM.T.C false (RG MM Q L) (s : ZMod Q))
    (w : Idx m₁ m₂ m₃ → ℂ) (ρ : Fin 3 → ℂ) (hw : ∀ l, listSum l w = 0) :
    ∃ c, vG MM.T Q (gIn MM Q L c) s = w ∧ ∀ l, listSum l (pG MM.T Q (gIn MM Q L c) s) = ρ l := by
  obtain ⟨aA, hA1, hA2, hA3, hA4⟩ := hA (fun i => w (Sum.inl i)) (ρ 0) (by rw [← listSum_zero]; exact hw 0)
  obtain ⟨aB, hB1, hB2, hB3, hB4⟩ := hB (fun i => w (Sum.inr (Sum.inl i))) (ρ 1)
    (by rw [← listSum_one]; exact hw 1)
  obtain ⟨aC, hC1, hC2, hC3, hC4⟩ := hC (fun i => w (Sum.inr (Sum.inr i))) (ρ 2)
    (by rw [← listSum_two]; exact hw 2)
  set a : Fin 3 → ZMod Q → ℂ := ![aA, aB, aC]
  have hsupp : ∀ l u, u ∉ digits MM Q l → a l u = 0 := by
    intro l u hu
    fin_cases l
    · exact supp_of_arcReps Q MM.T.A true hA1 u hu
    · exact supp_of_arcReps Q MM.T.B true hB1 u hu
    · exact supp_of_arcReps Q MM.T.C false hC1 u hu
  have hvan : ∀ l, ∀ t ∈ Srun Q (RG MM Q L), transformOf Q (a l) t = 0 := by
    intro l t ht
    fin_cases l
    exacts [hA2 t ht, hB2 t ht, hC2 t ht]
  obtain ⟨c, hc⟩ := exists_gIn MM Q L a fun l =>
    Submodule.mem_inf.2 ⟨transformOf_mem_Vspace Q _ (hsupp l), fun t ht => hvan l t ht⟩
  refine ⟨c, ?_, fun l => ?_⟩
  · rw [hc, vG, Vz_eq_vData]
    funext u
    rcases u with i | i | i
    · exact congrFun hA3 i
    · exact congrFun hB3 i
    · exact congrFun hC3 i
  · obtain ⟨e0, e1, e2⟩ := listSum_Pz MM Q a (s : ZMod Q)
    rw [hc, pG]
    fin_cases l
    · exact e0.trans hA4
    · exact e1.trans hB4
    · exact e2.trans hC4

end Surj

/-! ### the injection `P → OptG` -/

section Inject

variable (MM : MatchedMinimum m₁ m₂ m₃) (Rsp : SeparatedResponse m₁ m₂ m₃) (Q : ℕ) [NeZero Q] (L : ℕ)

theorem transform_coef (X0 : Finset (ZMod Q)) {Y : ZMod Q → ℂ} (hY : Y ∈ Vspace Q X0) :
    transformOf Q (fun u => coefL Q u Y) = Y := by
  conv_rhs => rw [(eq_sum_coef Q _ hY).1]
  funext t
  simp [transformOf, Finset.sum_apply, chi]

theorem mem_Omega_of_OG {s : ℕ} (hs : s ∈ OG MM.T Q) : (s : ZMod Q) ∈ Omega Q (RG MM Q L) := by
  obtain ⟨h1, h2⟩ := mem_Icc.1 hs
  have hR : RG MM Q L < s := by unfold RG; omega
  simp only [Omega, Srun, Set.mem_compl_iff, Set.mem_setOf_eq, not_and, not_le]
  intro h
  rcases Nat.lt_or_ge s Q with hlt | hge
  · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; exact hR
  · have : s = Q := le_antisymm h2 hge
    subst this
    simp at h

theorem mem_Srun_of_SG (hRQ : RG MM Q L < Q) {s : ℕ} (hs : s ∈ SG MM.T Q L) :
    (s : ZMod Q) ∈ Srun Q (RG MM Q L) := by
  obtain ⟨h1, h2⟩ := mem_Icc.1 hs
  have hlt : s < Q := by unfold RG at hRQ; omega
  refine ⟨?_, ?_⟩ <;> rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  · exact h1
  · exact h2

/-- **the injection of `prop:outputs`**: at an input with `x₁ ≠ 0` on `Ω` and the line property at every
`s ∈ 𝒮`, `dim P ≤ dim OptG` -/
theorem finrank_multipliers_le (c : InV MM Q L → ℂ) (hRQ : RG MM Q L < Q)
    (hsmall : ∀ l, RG MM Q L + (digits MM Q l).card ≤ Q)
    (h0 : ∀ s ∈ Omega Q (RG MM Q L), inputsOf Q (RG MM Q L) (digits MM Q) c 0 s ≠ 0)
    (hline : ∀ s ∈ SG MM.T Q L, LineAt MM.T Rsp (vG MM.T Q (gIn MM Q L c) s) (pG MM.T Q (gIn MM Q L c) s)) :
    finrank ℂ (multipliers Q (RG MM Q L) (digits MM Q) (inputsOf Q (RG MM Q L) (digits MM Q) c)) ≤
      finrank ℂ (OptG MM.T Rsp Q L (gIn MM Q L c)) := by
  classical
  set R := RG MM Q L
  set X0 := digits MM Q
  set x := inputsOf Q R X0 c
  set P := multipliers Q R X0 x
  have hx : (fun l => transformOf Q (gIn MM Q L c l)) = x := transform_gIn_fun MM Q L c
  -- the map
  let Φ₀ : P →ₗ[ℂ] (DIx MM.T Q → ℂ) := LinearMap.pi fun j =>
    ((1 / (Q : ℂ)) • ∑ t : ZMod Q, (zeta Q ^ (t.val * (-(((j.2 : ℤ) : ZMod Q))).val)) •
      evalExt Q R X0 x hsmall (listOf j.1) t)
  set cY : P → Fin 3 → ZMod Q → ℂ := fun f l u => coefL Q u (extOf Q R X0 x l f.1)
  have hΦ : ∀ f, Φ₀ f = fun j => cY f (listOf j.1) ((j.2 : ℤ) : ZMod Q) := by
    intro f; funext j
    simp only [Φ₀, cY, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      evalExt, LinearMap.coe_mk, AddHom.coe_mk, coefL, smul_eq_mul]
    congr 1
    exact sum_congr rfl fun t _ => mul_comm _ _
  have hext : ∀ f : P, ∀ l, IsExt Q R X0 x l f.1 (extOf Q R X0 x l f.1) := fun f l => extOf_spec Q R X0 x f.2 l
  have hcY : ∀ f : P, ∀ l u, u ∉ X0 l → cY f l u = 0 := fun f l u hu =>
    (eq_sum_coef Q _ (hext f l).1).2 u hu
  have hyG : ∀ f : P, ∀ s l, yG MM.T Q (Φ₀ f) s l = extOf Q R X0 x l f.1 (s : ZMod Q) := by
    intro f s l
    rw [hΦ, yG_coef MM Q (cY f) (hcY f) s l, transform_coef Q (X0 l) (hext f l).1]
  -- membership
  have hmem : ∀ f : P, Φ₀ f ∈ OptG MM.T Rsp Q L (gIn MM Q L c) := by
    intro f
    refine ⟨fun s hs l l' => ?_, fun s hs l l' => ?_⟩
    · have hO := mem_Omega_of_OG MM Q L hs
      rw [hyG, hyG, (hext f l).2 _ hO, (hext f l').2 _ hO]
      simp only [xG, transform_gIn]
      ring
    · have hS := mem_Srun_of_SG MM Q L hRQ hs
      have hf' : f.1 ∈ multipliers Q R X0 (fun l => transformOf Q (gIn MM Q L c l)) := by rw [hx]; exact f.2
      have hY' : ∀ l, IsExt Q R X0 (fun l => transformOf Q (gIn MM Q L c l)) l f.1 (extOf Q R X0 x l f.1) := by
        rw [hx]; exact hext f
      obtain ⟨y, hy, hsum⟩ := tripleInKernel' Q MM R (gIn MM Q L c) (gIn_supp MM Q L c)
        (gIn_vanish MM Q L c) f.1 hf' (s : ZMod Q) hS _ hY'
      obtain ⟨hden, hspan⟩ := hline s hs
      have hin : (fun l => listSum l y) ∈ Submodule.span ℂ
          {fun l => listSum l (pG MM.T Q (gIn MM Q L c) s) + Rsp.F l (vG MM.T Q (gIn MM Q L c) s)} := by
        rw [← hspan]
        exact Submodule.mem_map_of_mem (f := LinearMap.pi fun l : Fin 3 =>
          (listSum l : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ)) (by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hy)
      obtain ⟨ψ, hψ⟩ := Submodule.mem_span_singleton.1 hin
      have hval : ∀ l, extOf Q R X0 x l f.1 (s : ZMod Q) =
          ψ * (listSum l (pG MM.T Q (gIn MM Q L c) s) + Rsp.F l (vG MM.T Q (gIn MM Q L c) s)) := by
        intro l
        rw [← hsum l]
        exact (congrFun hψ l).symm
      have hrN : ∀ l, rNG MM.T Rsp Q (gIn MM Q L c) s l =
          (listSum l (pG MM.T Q (gIn MM Q L c) s) + Rsp.F l (vG MM.T Q (gIn MM Q L c) s)) *
            rDG MM.T Rsp Q (gIn MM Q L c) s l := by
        intro l
        have := hden l
        simp only [rNG, rDG, SeparatedResponse.F]
        field_simp
      rw [hyG, hyG, hval, hval, hrN, hrN]
      ring
  -- injectivity
  let Φ : P →ₗ[ℂ] OptG MM.T Rsp Q L (gIn MM Q L c) := Φ₀.codRestrict _ hmem
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have hf0 : Φ₀ f = 0 := by
      have := congrArg Subtype.val hf
      simpa [Φ] using this
    apply Subtype.ext
    funext n
    by_cases hn : n ∈ Srun Q R
    · exact f.2.1 n hn
    · have hO : n ∈ Omega Q R := hn
      have h1 : extOf Q R X0 x 0 f.1 n = 0 := by
        have := hyG f n.val 0
        rw [hf0, ZMod.natCast_zmod_val] at this
        rw [← this]
        simp [yG]
      rw [(hext f 0).2 n hO] at h1
      exact (mul_eq_zero.1 h1).resolve_right (h0 n hO)
  exact LinearMap.finrank_le_finrank_of_injective hinj

end Inject

end S3.Out
