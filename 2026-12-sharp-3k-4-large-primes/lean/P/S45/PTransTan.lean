import P.S45.BranchLibTrans
import P.S45.BranchLibChain

/-!
# S45/PTransTan — the differential of a projected equation on the graph is proportional to `ν_l`

For `f` in the variables of list `l` vanishing on the graph points of a focal chart `G`, at a chart point `(t, v)`
and for every vector `z`,

  `Σ_a ∂_a f(e^t, e^{tb} y) (e^{tb} z)_a = (Σ_a ∂_a f(e^t, e^{tb} y) (e^{tb} e_l)_a) · ν_l(z)`     (`phi_eq`)

(w2-a6.tex `prop:w2-planes` (b): "proportional to `ν_i` in the list variables"). Proof: differentiate `f ∘ graph = 0`
along `v + s·π_l z` (a direction of `E`); the tangent vector agrees on list `l` with `π_l z + t ∂p_l(π_l z) e_l`,
and `z` agrees on list `l` with `π_l z + (Σ_l z) e_l`. The product structure of the chart is not used.

Consequence (`transAt_of_ne`): `TransAt G T f l t v` at every chart point where some `∂_a f` is nonzero.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

namespace PTrans

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
  {f : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {l : Fin 3} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ}

/-- the graph point over `(t, v)` in full arc coordinates -/
def gpt (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) :
    ℂ × (Idx m₁ m₂ m₃ → ℂ) :=
  (Complex.exp t, scl T t (G.y t v))

/-- the differential of `f` in the `x` variables at the graph point, applied to `e^{tb} x` -/
def phi (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (t : ℂ)
    (v x : Idx m₁ m₂ m₃ → ℂ) : ℂ :=
  ∑ a, evalZX (gpt G T t v) (pderiv (some a) f) * scl T t x a

theorem phi_add (x x' : Idx m₁ m₂ m₃ → ℂ) : phi G T f t v (x + x') = phi G T f t v x + phi G T f t v x' := by
  simp only [phi, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem phi_smul (c : ℂ) (x : Idx m₁ m₂ m₃ → ℂ) : phi G T f t v (c • x) = c * phi G T f t v x := by
  simp only [phi, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem pderiv_eq_zero_of_onlyList (hf : OnlyList l f) {a : Idx m₁ m₂ m₃} (ha : listOf a ≠ l) :
    pderiv (some a) f = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro hmem
  obtain ⟨d, hd, hda⟩ := (mem_vars_iff_mem_support (some a)).1 hmem
  exact ha (hf d hd a (Finsupp.mem_support_iff.1 hda))

theorem phi_congr (hf : OnlyList l f) {x x' : Idx m₁ m₂ m₃ → ℂ} (h : ∀ a, listOf a = l → x a = x' a) :
    phi G T f t v x = phi G T f t v x' := by
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : listOf a = l
  · rw [scl_apply, scl_apply, h a ha]
  · rw [pderiv_eq_zero_of_onlyList hf ha]
    simp [evalZX]

theorem graph_zero (hf0 : ∀ pt ∈ G.graphPoints T, evalZX pt f = 0) {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ}
    (hp : G.Pt t v) : evalZX (gpt G T t v) f = 0 :=
  hf0 _ ⟨t, v, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, rfl⟩

/-- the differential kills the tangent vectors of the graph at fixed `t` -/
theorem phi_tg (hG : IsFocalChart T Rsp G) (hf0 : ∀ pt ∈ G.graphPoints T, evalZX pt f = 0) (hp : G.Pt t v)
    {w : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) :
    phi G T f t v (S3.tg G t v w) = 0 := by
  have hd := S3.differentiableAt_p hG (S3.pt_mem_box G hp)
  have hy : HasDerivAt (fun s : ℂ => G.y t (v + s • w)) (S3.tg G t v w) 0 := by
    have h1 : HasDerivAt (fun s : ℂ => v + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add v
    exact (S3.hasFDerivAt_y (G := G) hd).comp_hasDerivAt_of_eq (0 : ℂ) h1 (by simp)
  have K := BranchLib.hasDerivAt_eval f
    (y := fun s o => Option.elim o (Complex.exp t) (scl T t (G.y t (v + s • w))))
    (y' := fun o => Option.elim o 0 (scl T t (S3.tg G t v w))) (s := 0) (fun o => by
      cases o with
      | none => exact hasDerivAt_const _ _
      | some a => exact (hasDerivAt_pi.1 hy a).const_mul (Complex.exp (t * (T.startOf a : ℂ))))
  have hc : ContinuousAt (fun s : ℂ => ‖v + s • w - G.v₀‖) 0 := by fun_prop
  have hev : ∀ᶠ s : ℂ in nhds 0, ‖v + s • w - G.v₀‖ < G.ρ :=
    hc.eventually_lt continuousAt_const (by simpa using hp.2.2.2)
  have hz : (fun _ : ℂ => (0 : ℂ)) =ᶠ[nhds 0]
      fun s => eval (fun o => Option.elim o (Complex.exp t) (scl T t (G.y t (v + s • w)))) f := by
    filter_upwards [hev] with s hs
    exact (graph_zero hf0 (t := t) (v := v + s • w)
      ⟨hp.1, hp.2.1, Submodule.add_mem _ hp.2.2.1 (Submodule.smul_mem _ s hw), hs⟩).symm
  have h0 := (K.congr_of_eventuallyEq hz).unique (hasDerivAt_const (0 : ℂ) (0 : ℂ))
  rw [Fintype.sum_option] at h0
  simp only [Option.elim_none, mul_zero, zero_add, Option.elim_some, zero_smul, add_zero] at h0
  exact h0

theorem eVec_off {i : Fin 3} {a : Idx m₁ m₂ m₃} (h : listOf a ≠ i) : (eVec i : Idx m₁ m₂ m₃ → ℂ) a = 0 :=
  S3.eVec_onList i a h

/-- a nonempty list has its unit vector (no hypothesis on the other lists) -/
theorem exists_single {a₀ : Idx m₁ m₂ m₃} (h : listOf a₀ = l) :
    ∃ r : Idx m₁ m₂ m₃, listOf r = l ∧ (eVec l : Idx m₁ m₂ m₃ → ℂ) = Pi.single r 1 := by
  subst h
  rcases a₀ with i | j | k
  · refine ⟨Sum.inl ⟨0, i.pos⟩, rfl, ?_⟩
    change (eVec 0 : Idx m₁ m₂ m₃ → ℂ) = _
    funext a
    rcases a with i' | j' | k' <;> simp [eVec, Pi.single_apply, Fin.ext_iff]
  · refine ⟨Sum.inr (Sum.inl ⟨0, j.pos⟩), rfl, ?_⟩
    change (eVec 1 : Idx m₁ m₂ m₃ → ℂ) = _
    funext a
    rcases a with i' | j' | k' <;> simp [eVec, Pi.single_apply, Fin.ext_iff]
  · refine ⟨Sum.inr (Sum.inr ⟨0, k.pos⟩), rfl, ?_⟩
    change (eVec 2 : Idx m₁ m₂ m₃ → ℂ) = _
    funext a
    rcases a with i' | j' | k' <;> simp [eVec, Pi.single_apply, Fin.ext_iff]

/-- `π_l z ∈ E` (no nonemptiness hypothesis) -/
theorem projL_mem_E' (l : Fin 3) (z : Idx m₁ m₂ m₃ → ℂ) :
    FocalChart.projL l z ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := by
  classical
  refine (Submodule.mem_iInf _).2 fun i => ?_
  change ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i), FocalChart.projL l z a = 0
  by_cases hi : i = l
  · subst hi
    rcases (Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i)).eq_empty_or_nonempty with he | ⟨a₀, ha₀⟩
    · rw [he, Finset.sum_empty]
    · obtain ⟨r, hr, hre⟩ := exists_single (Finset.mem_filter.1 ha₀).2
      have h1 : ∀ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i),
          FocalChart.projL i z a = z a - (Pi.single r (1 : ℂ) : Idx m₁ m₂ m₃ → ℂ) a * listSum i z := by
        intro a ha
        simp only [FocalChart.projL, (Finset.mem_filter.1 ha).2, ite_true, hre]
      have h2 : ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i), (Pi.single r (1 : ℂ) : Idx m₁ m₂ m₃ → ℂ) a = 1 := by
        rw [Finset.sum_eq_single r]
        · simp
        · intro b _ hb; simp [hb]
        · intro hr'; exact absurd (by simp [hr]) hr'
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul, h2, one_mul]
      exact sub_self _
  · refine Finset.sum_eq_zero fun a ha => ?_
    have : listOf a ≠ l := fun h => hi ((Finset.mem_filter.1 ha).2.symm.trans h)
    simp only [FocalChart.projL, this, ite_false]

/-- **the differential is proportional to `ν_l`** -/
theorem phi_eq (hG : IsFocalChart T Rsp G) (hf : OnlyList l f)
    (hf0 : ∀ pt ∈ G.graphPoints T, evalZX pt f = 0) (hp : G.Pt t v) (z : Idx m₁ m₂ m₃ → ℂ) :
    phi G T f t v z = phi G T f t v (eVec l) * G.nu t v z l := by
  have hd := S3.differentiableAt_p hG (S3.pt_mem_box G hp)
  set w := FocalChart.projL l z with hw
  set q := fderiv ℂ (fun w' => G.p t w') v w with hq
  have hz : phi G T f t v z = phi G T f t v (w + listSum l z • eVec l) := phi_congr hf fun a ha => by
    simp only [hw, FocalChart.projL, ha, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have htg : phi G T f t v (S3.tg G t v w) = phi G T f t v (w + (t * q l) • eVec l) :=
    phi_congr hf fun a ha => by
      have he : (S3.eOf q : Idx m₁ m₂ m₃ → ℂ) a = q l * eVec l a := by
        simp only [S3.eOf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single l]
        · intro i _ hi
          rw [eVec_off (fun h => hi (ha.symm.trans h).symm), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [S3.tg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hq, he]
      ring
  have h0 := phi_tg hG hf0 hp (projL_mem_E' l z)
  rw [← hw, htg, phi_add, phi_smul] at h0
  have hdG : G.dG t v l w = -q l := by
    change -(fderiv ℂ (fun v' => G.p t v' l) v w) = -q l
    rw [S3.fderiv_comp_apply hd l w]
  have hν : G.nu t v z l = listSum l z + t * G.dG t v l w := rfl
  rw [hz, phi_add, phi_smul, hν, hdG]
  linear_combination h0

/-- **`TransAt` where some partial derivative is nonzero at the graph point** -/
theorem transAt_of_ne (hG : IsFocalChart T Rsp G) (hf : OnlyList l f)
    (hf0 : ∀ pt ∈ G.graphPoints T, evalZX pt f = 0) (hp : G.Pt t v) (a : Idx m₁ m₂ m₃)
    (ha : evalZX (gpt G T t v) (pderiv (some a) f) ≠ 0) : BranchLib.TransAt G T f l t v := by
  classical
  intro w _ hν
  change phi G T f t v w ≠ 0
  rw [phi_eq hG hf hf0 hp]
  refine mul_ne_zero (fun hE => ?_) hν
  have h1 := phi_eq hG hf hf0 hp (Pi.single a 1)
  rw [hE, zero_mul] at h1
  have h2 : phi G T f t v (Pi.single a 1) =
      evalZX (gpt G T t v) (pderiv (some a) f) * Complex.exp (t * (T.startOf a : ℂ)) := by
    simp only [phi, scl_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h2] at h1
  exact ha ((mul_eq_zero.1 h1).resolve_right (Complex.exp_ne_zero _))

end PTrans

end S45

end Circle
