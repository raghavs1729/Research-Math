import P.S5.MarkedSys

/-!
# S5/MarkedA — B5.7(a): the projection to the coefficients of one list is locally onto

graphroots.md l.105–115; w2-a89.tex: "vary the `t_s` to keep that list's equations, by simplicity of
the roots, then adjust the other lists". Inputs at the initial tuple `ξ0`: `u_l(X0(ξ_s)) = 0`,
`B_l(X0(ξ_s)) ≠ 0`, the simple-root quantities `rootDer ≠ 0`, and interpolation on each list (values of
`u_l(Γ(ξ_s))` prescribed by a perturbation `Γ` supported on list `l`).
-/

open Polynomial Matrix Finset Filter Topology

noncomputable section

namespace Circle.S5c

open Circle

variable {m₁ m₂ m₃ : ℕ}

/-- `p` on list `j`, `c` elsewhere -/
def mixL {lo hi : Idx m₁ m₂ m₃ → ℤ} (j : Fin 3) (p c : digs lo hi → ℂ) : digs lo hi → ℂ :=
  fun d => if listOf d.1.1 = j then p d else c d

/-- the mixing as a continuous linear map -/
def mixCLM (lo hi : Idx m₁ m₂ m₃ → ℤ) (j : Fin 3) (m : ℕ) :
    (digs lo hi → ℂ) × ((digs lo hi → ℂ) × (Fin m → ℂ)) →L[ℂ] (digs lo hi → ℂ) × (Fin m → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (mixL j x.1 x.2.1, x.2.2)
      map_add' := fun x y => by
        ext d <;> simp only [mixL, Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split_ifs <;> rfl
      map_smul' := fun r x => by
        ext d <;> simp only [mixL, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply] <;>
          split_ifs <;> rfl }

theorem mixCLM_apply (lo hi : Idx m₁ m₂ m₃ → ℤ) (j : Fin 3) (m : ℕ)
    (x : (digs lo hi → ℂ) × ((digs lo hi → ℂ) × (Fin m → ℂ))) :
    mixCLM lo hi j m x = (mixL j x.1 x.2.1, x.2.2) := rfl

/-- `u_l(Γ(t))` depends only on the perturbation on list `l` -/
theorem listSum_pertPoly_congr {lo hi : Idx m₁ m₂ m₃ → ℤ} (l : Fin 3) (γ₁ γ₂ : digs lo hi → ℂ)
    (h : ∀ d : digs lo hi, listOf d.1.1 = l → γ₁ d = γ₂ d) (t : ℂ) :
    listSum l (evalFamily (pertPoly γ₁) t) = listSum l (evalFamily (pertPoly γ₂) t) := by
  change ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), (pertPoly γ₁ a).eval t =
    ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l), (pertPoly γ₂ a).eval t
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [pertPoly]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [h _ (Finset.mem_filter.mp ha).2]

theorem pertPoly_zero_of {lo hi : Idx m₁ m₂ m₃ → ℤ} (γ : digs lo hi → ℂ) (a : Idx m₁ m₂ m₃)
    (h : ∀ d : digs lo hi, d.1.1 = a → γ d = 0) : pertPoly γ a = 0 := by
  simp only [pertPoly]
  exact Finset.sum_eq_zero fun u _ => by rw [h _ rfl, C_0, zero_mul]

theorem coefAdd_zero {lo hi : Idx m₁ m₂ m₃ → ℤ} (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ) :
    coefAdd (lo := lo) (hi := hi) ξ0 0 = ξ0 := by
  funext a u; simp [coefAdd]

/-- the sum over the list of `∂_a f_l · Γ_a` at a base point on `u_l = 0` -/
theorem sum_pderiv_pert (l : Fin 3) (f : MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (B : MvPolynomial (Idx m₁ m₂ m₃) ℂ) (hB : atOne f = uPoly l * B) (v : Idx m₁ m₂ m₃ → ℂ)
    (hv : listSum l v = 0) (Γ : Idx m₁ m₂ m₃ → ℂ) :
    ∑ a, evalZX (1, v) (MvPolynomial.pderiv (some a) f) * Γ a =
      MvPolynomial.eval v B * listSum l Γ := by
  simp only [pderiv_at_one l f B hB v hv, ite_mul, zero_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
  rfl

/-- **B5.7(a)** at an initial tuple with the stated properties -/
theorem marked_a (lo hi : Idx m₁ m₂ m₃ → ℤ) (Q : ℕ) (f : Fin 3 → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    {m : ℕ} (ξs : Fin m → ℂ) (ξ0 : Idx m₁ m₂ m₃ → ℤ → ℂ)
    (B : Fin 3 → MvPolynomial (Idx m₁ m₂ m₃) ℂ) (hB : ∀ l, atOne (f l) = uPoly l * B l)
    (hξQ : ∀ s, ξs s ^ Q = 1)
    (hsum : ∀ l s, listSum l (evalFamily (digitFamily lo hi ξ0) (ξs s)) = 0)
    (hBne : ∀ l s, MvPolynomial.eval (evalFamily (digitFamily lo hi ξ0) (ξs s)) (B l) ≠ 0)
    (hroot : ∀ l s, rootDer lo hi Q (f l) ξs ξ0 s ≠ 0)
    (hinterp : ∀ (l : Fin 3) (g : Fin m → ℂ), ∃ γ : digs lo hi → ℂ,
      (∀ d : digs lo hi, listOf d.1.1 ≠ l → γ d = 0) ∧
      ∀ s, listSum l (evalFamily (pertPoly γ) (ξs s)) = g s)
    (j : Fin 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ η : Idx m₁ m₂ m₃ → ℤ → ℂ,
      (∀ a u, listOf a = j → ‖η a u - ξ0 a u‖ < δ) →
      ∃ (t : Fin m → ℂ) (ξ : Idx m₁ m₂ m₃ → ℤ → ℂ),
        MarkedSystem f Q m lo hi t ξ ∧
        (∀ a u, listOf a = j → ξ a u = η a u) ∧ (∀ s, ‖t s - ξs s‖ < ε) ∧
        ∀ a u, ‖ξ a u - ξ0 a u‖ < ε := by
  classical
  let G : (digs lo hi → ℂ) × ((digs lo hi → ℂ) × (Fin m → ℂ)) → (Fin 3 × Fin m → ℂ) :=
    fun x => sysMap lo hi Q f ξs ξ0 (mixCLM lo hi j m x)
  have hGa : AnalyticAt ℂ G (0, (0, 0)) :=
    (analyticAt_sysMap lo hi Q f ξs ξ0 _).comp ((mixCLM lo hi j m).analyticAt _)
  have hbase1 : ∀ s, basePt lo hi Q ξs ξ0 s = (1, evalFamily (digitFamily lo hi ξ0) (ξs s)) := by
    intro s; simp [basePt, hξQ s]
  have hG0 : G (0, (0, 0)) = 0 := by
    funext ⟨l, s⟩
    simp only [G, mixCLM_apply, sysMap, Pi.zero_apply, add_zero]
    have hm : mixL (lo := lo) (hi := hi) j 0 0 = 0 := by funext d; simp [mixL]
    rw [hm, coefAdd_zero, hξQ s]
    exact eval_at_one_zero l (f l) (B l) (hB l) _ (hsum l s)
  -- the onto partial derivative
  have hD := hGa.differentiableAt.hasFDerivAt
  have hsurj : ∀ y : Fin 3 × Fin m → ℂ, ∃ w : (digs lo hi → ℂ) × (Fin m → ℂ),
      (fderiv ℂ G (0, (0, 0))) (0, w) = y := by
    intro y
    let δτ : Fin m → ℂ := fun s => y (j, s) / rootDer lo hi Q (f j) ξs ξ0 s
    have hγl : ∀ l, ∃ γ : digs lo hi → ℂ, (∀ d : digs lo hi, listOf d.1.1 ≠ l → γ d = 0) ∧
        ∀ s, listSum l (evalFamily (pertPoly γ) (ξs s)) =
          (y (l, s) - rootDer lo hi Q (f l) ξs ξ0 s * δτ s) /
            MvPolynomial.eval (evalFamily (digitFamily lo hi ξ0) (ξs s)) (B l) :=
      fun l => hinterp l _
    choose γl hγl0 hγlv using hγl
    let γ : digs lo hi → ℂ := fun d => γl (listOf d.1.1) d
    refine ⟨(γ, δτ), ?_⟩
    have hline : HasDerivAt (fun ε : ℂ => G ((0, (0, 0)) + ε • (0, (γ, δτ))))
        (fun ls : Fin 3 × Fin m => rootDer lo hi Q (f ls.1) ξs ξ0 ls.2 * δτ ls.2 +
          ∑ a, evalZX (basePt lo hi Q ξs ξ0 ls.2) (MvPolynomial.pderiv (some a) (f ls.1)) *
            (pertPoly (mixL j 0 γ) a).eval (ξs ls.2)) 0 := by
      have hfun : (fun ε : ℂ => G ((0, (0, 0)) + ε • (0, (γ, δτ)))) =
          fun ε : ℂ => sysMap lo hi Q f ξs ξ0 ((0, 0) + ε • (mixL j 0 γ, δτ)) := by
        funext ε
        simp only [G, mixCLM_apply, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add]
        congr 2
        funext d
        simp only [mixL, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        split_ifs <;> simp
      rw [hfun]
      exact hasDerivAt_pi.mpr fun ls => hasDerivAt_sysMap lo hi Q f ξs ξ0 _ δτ ls
    rw [HasFDerivAt.apply_eq_of_line hD hline]
    funext ⟨l, s⟩
    simp only [hbase1]
    rw [sum_pderiv_pert l (f l) (B l) (hB l) _ (hsum l s)]
    by_cases hl : l = j
    · subst hl
      have h0 : listSum l (fun a => (pertPoly (mixL l 0 γ) a).eval (ξs s)) = 0 := by
        have := listSum_pertPoly_congr l (mixL l 0 γ) 0 (fun d hd => by simp [mixL, hd]) (ξs s)
        refine this.trans ?_
        change ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = l),
          (pertPoly (0 : digs lo hi → ℂ) a).eval (ξs s) = 0
        exact Finset.sum_eq_zero fun a _ => by rw [pertPoly_zero_of 0 a (fun _ _ => rfl), eval_zero]
      rw [h0, mul_zero, add_zero]
      simp only [δτ]
      field_simp [hroot l s]
    · have h1 : listSum l (fun a => (pertPoly (mixL j 0 γ) a).eval (ξs s)) =
          listSum l (evalFamily (pertPoly (γl l)) (ξs s)) :=
        listSum_pertPoly_congr l _ _ (fun d hd => by
          simp only [mixL, γ]
          rw [if_neg (by rw [hd]; exact hl), hd]) (ξs s)
      rw [h1, hγlv l s]
      field_simp [hBne l s]
      ring
  obtain ⟨δ', hδ', hloc⟩ := local_onto G 0 (0, 0) (fderiv ℂ G (0, (0, 0)))
    hGa.hasStrictFDerivAt hG0 hsurj ε hε
  refine ⟨min δ' ε, lt_min hδ' hε, fun η hη => ?_⟩
  let p : digs lo hi → ℂ := fun d => if listOf d.1.1 = j then η d.1.1 d.1.2 - ξ0 d.1.1 d.1.2 else 0
  have hp : ‖p - 0‖ < δ' := by
    rw [sub_zero, pi_norm_lt_iff hδ']
    intro d
    simp only [p]
    split_ifs with h
    · exact lt_of_lt_of_le (hη _ _ h) (min_le_left _ _)
    · simpa using hδ'
  obtain ⟨⟨c, τ⟩, hce, hGce⟩ := hloc p hp
  simp only [Prod.mk_sub_mk, sub_zero] at hce
  have hcn : ‖c‖ < ε := lt_of_le_of_lt (le_max_left _ _) (by rwa [Prod.norm_def] at hce)
  have hτn : ‖τ‖ < ε := lt_of_le_of_lt (le_max_right _ _) (by rwa [Prod.norm_def] at hce)
  refine ⟨fun s => ξs s + τ s,
    fun a u => if listOf a = j then η a u else coefAdd ξ0 c a u, ?_, ?_, ?_, ?_⟩
  · -- the system holds
    have hfam : digitFamily lo hi (fun a u => if listOf a = j then η a u else coefAdd ξ0 c a u) =
        digitFamily lo hi (coefAdd ξ0 (mixL j p c)) := by
      funext a
      simp only [digitFamily]
      refine Finset.sum_congr rfl fun u hu => ?_
      congr 2
      simp only [coefAdd, dif_pos (mem_digs.mpr hu), mixL, p]
      split_ifs <;> ring
    intro l s
    have := congrFun hGce (l, s)
    simp only [G, mixCLM_apply, sysMap, Pi.zero_apply] at this
    rw [hfam]
    exact this
  · intro a u ha; simp [ha]
  · intro s
    simp only [add_sub_cancel_left]
    exact lt_of_le_of_lt (norm_le_pi_norm τ s) hτn
  · intro a u
    show ‖(if listOf a = j then η a u else coefAdd ξ0 c a u) - ξ0 a u‖ < ε
    split_ifs with ha
    · exact lt_of_lt_of_le (hη a u ha) (min_le_right _ _)
    · simp only [coefAdd, add_sub_cancel_left]
      split_ifs with hd
      · exact lt_of_le_of_lt (norm_le_pi_norm c _) hcn
      · simpa using hε

end Circle.S5c
