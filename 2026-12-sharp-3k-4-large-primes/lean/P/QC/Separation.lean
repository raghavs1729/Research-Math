import P.QC.Lite
import P.QC.Resp

/-!
# QC/Separation — separation of the residual vector from the product structure (Q18)

`kappaIndep_of_product`: for a trio with nonempty lists, `2r ≤ 2k + 2`, `j = 0` and `b_D ≤ b_E`, the
residual vector separates by lists (`Grid.KappaIndep T`, the grid block's named form of the separation
step). Source: `w2-a6.tex`, Lemma `lem:w2-product`, last paragraph ("Separation"), read at `a = 1/4`
((I8) of `w3-setup.tex`); QUARTER.md Q18.

Proof. Let `κ = −N/D` be an invariant rational representative (the grid `exists_kappaRep`, here
`exists_kappaRep_t`, from `j = 0`) and `R = N/D` the unseparated response; it has the line property
(`kresp_line_t`). At a generic point `v₀ ∈ E` there is a focal chart for `R` (`focalChart_at_r`), and the
chart has the product structure (`focalProduct_proof_r`, from `b_D ≤ b_E`). At `t = 0` this says
`R_l(v) = R_l(v')` for `v, v' ∈ E` near `v₀` with the same list-`l` data. So the polynomial
`N_l(x) D(x') − N_l(x') D(x)`, `x' = mixV l x y`, vanishes on an open set, hence identically; at generic
`(x, y)` both residual vectors are given by `K.spec`, and the uniqueness of the residual vector
(`kappa_unique`) finishes.
-/

open Finset Matrix Module MvPolynomial Filter Topology

noncomputable section

namespace Circle.QC

open S3 Grid

variable {m₁ m₂ m₃ : ℕ}

/-- list `l` from `x`, the other lists from `y`, as polynomials in `z = (x, y)` (copy of the grid's
`mixSub`, `Grid/SepIndep.lean`) -/
def mixSubQ (l : Fin 3) : Idx m₁ m₂ m₃ → MvPolynomial (Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃) ℂ :=
  fun a => if listOf a = l then X (Sum.inl a) else X (Sum.inr a)

theorem eval_mixSubQ (l : Fin 3) (z : Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃ → ℂ)
    (p : MvPolynomial (Idx m₁ m₂ m₃) ℂ) :
    eval z (aeval (mixSubQ l) p) =
      eval (mixV l (fun a => z (Sum.inl a)) (fun a => z (Sum.inr a))) p := by
  rw [eval_aeval_sub]
  refine congrArg (fun v => eval v p) (funext fun a => ?_)
  simp only [mixSubQ, mixV]
  split_ifs <;> simp

theorem mixSubQ_ne {l : Fin 3} {p : MvPolynomial (Idx m₁ m₂ m₃) ℂ} (hp : p ≠ 0) :
    aeval (mixSubQ l) p ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero'' p hp
  intro h
  apply hx₀
  have := congrArg (eval (Sum.elim x₀ x₀)) h
  rw [eval_mixSubQ, map_zero] at this
  have e : mixV l (fun a => (Sum.elim x₀ x₀ : Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃ → ℂ) (Sum.inl a))
      (fun a => (Sum.elim x₀ x₀ : Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃ → ℂ) (Sum.inr a)) = x₀ := by
    funext a; simp [mixV]
  rw [e] at this
  exact this

theorem continuous_mixV (l : Fin 3) :
    Continuous (fun z : Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃ → ℂ =>
      mixV l (fun a => z (Sum.inl a)) (fun a => z (Sum.inr a))) := by
  refine continuous_pi fun a => ?_
  simp only [mixV]
  split_ifs
  · exact continuous_apply _
  · exact continuous_apply _

theorem mixV_self (l : Fin 3) (v : Idx m₁ m₂ m₃ → ℂ) : mixV l v v = v := by
  funext a; simp [mixV]

theorem mixV_mem_zeroSum (l : Fin 3) {v w : Idx m₁ m₂ m₃ → ℂ}
    (hv : v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (hw : w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) :
    mixV l v w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := by
  have e : mixV l v w = projE' (mixV l v w) := by
    rw [projE'_mixV, S3.projE'_of_mem hv, S3.projE'_of_mem hw]
  rw [e]; exact S3.projE'_mem _

/-- **Q18: the separation of the residual vector from the product structure** -/
theorem kappaIndep_of_product (T : Trio m₁ m₂ m₃) (hcounts : 1 ≤ m₁ ∧ 1 ≤ m₂ ∧ 1 ≤ m₃)
    (hbound : twoR T ≤ twoK T + 2) (hj : jOf T (genE (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) = 0)
    (hb4 : bDs T ≤ bEs T) : KappaIndep T := by
  have h₁ : 0 < m₁ := by omega
  have h₂ : 0 < m₂ := by omega
  have h₃ : 0 < m₃ := by omega
  have hn : Nonempty3 m₁ m₂ m₃ := ⟨h₁, h₂, h₃⟩
  obtain ⟨K⟩ := exists_kappaRep_t (⟨T, hcounts⟩ : Lite m₁ m₂ m₃) hj
  set R : Resp m₁ m₂ m₃ := ⟨K.N, fun _ => K.D⟩ with hRdef
  have hR : IsLineR T R := kresp_line_t (⟨T, hcounts⟩ : Lite m₁ m₂ m₃) K
  obtain ⟨J, c₁, hJ, hcard, hc₁, hc₁A⟩ := exists_generic_J T hn
  obtain ⟨c, hc, hden, hΦ⟩ := Phi_zero_eq_F_r T hn R hR hJ hcard hc₁ hc₁A
  obtain ⟨x₀, hx₀⟩ := exists_eval_ne_zero'' (c * c₁) (mul_ne_zero hc hc₁)
  rw [eval_mul] at hx₀
  set v₀ := projE' x₀
  have hv₀ : v₀ ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := S3.projE'_mem x₀
  obtain ⟨G, hGv, hG⟩ := focalChart_at_r T hn R hbound hJ hcard hv₀ (hc₁A x₀ (right_ne_zero_of_mul hx₀))
    (hden x₀ (left_ne_zero_of_mul hx₀)) hΦ
  have hP : FocalProduct G := focalProduct_proof_r T hn hbound R hb4 G hG
  obtain ⟨-, hε, hρ, -, hp0, -⟩ := hG
  have hD₀ : eval v₀ K.D ≠ 0 := hden x₀ (left_ne_zero_of_mul hx₀) 0
  -- the response is local at `t = 0`
  have hloc : ∀ (l : Fin 3) (v v' : Idx m₁ m₂ m₃ → ℂ), v ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
      v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → ‖v - v₀‖ < G.ρ → ‖v' - v₀‖ < G.ρ →
      (∀ a, listOf a = l → v a = v' a) → R.F l v = R.F l v' := by
    intro l v v' hv hv' hvr hv'r hvv
    rw [← hGv] at hvr hv'r
    have := hP 0 v v' l (by simpa using hε) hv hv' hvr hv'r hvv
    rw [hp0 v hvr l, hp0 v' hv'r l] at this
    exact neg_inj.1 this
  intro l
  -- the polynomial identity
  set Q : MvPolynomial (Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃) ℂ :=
    rename Sum.inl (K.N l) * aeval (mixSubQ l) K.D - aeval (mixSubQ l) (K.N l) * rename Sum.inl K.D
  have hQev : ∀ z, eval z Q = eval (fun a => z (Sum.inl a)) (K.N l) *
      eval (mixV l (fun a => z (Sum.inl a)) (fun a => z (Sum.inr a))) K.D -
      eval (mixV l (fun a => z (Sum.inl a)) (fun a => z (Sum.inr a))) (K.N l) *
      eval (fun a => z (Sum.inl a)) K.D := by
    intro z
    simp only [Q, map_sub, map_mul, eval_rename, eval_mixSubQ]
    rfl
  have hQ : Q = 0 := by
    by_contra hQ0
    -- an open set around `(v₀, v₀)` on which `Q` vanishes
    set z₀ : Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃ → ℂ := Sum.elim v₀ v₀
    have hx : Continuous (fun z : Idx m₁ m₂ m₃ ⊕ Idx m₁ m₂ m₃ → ℂ => fun a => z (Sum.inl a)) :=
      continuous_pi fun a => continuous_apply _
    have hm := continuous_mixV (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l
    have hz₀x : (fun a => z₀ (Sum.inl a)) = v₀ := rfl
    have hz₀m : mixV l (fun a => z₀ (Sum.inl a)) (fun a => z₀ (Sum.inr a)) = v₀ := mixV_self l v₀
    have hpv₀ : projE' v₀ = v₀ := S3.projE'_of_mem hv₀
    have e1 : ∀ᶠ z in 𝓝 z₀, ‖projE' (fun a => z (Sum.inl a)) - v₀‖ < G.ρ := by
      refine ((continuous_projE'.comp hx).sub continuous_const).norm.continuousAt.eventually_lt
        continuousAt_const ?_
      show ‖projE' v₀ - v₀‖ < G.ρ
      rw [hpv₀, sub_self, norm_zero]; exact hρ
    have e2 : ∀ᶠ z in 𝓝 z₀,
        ‖projE' (mixV l (fun a => z (Sum.inl a)) (fun a => z (Sum.inr a))) - v₀‖ < G.ρ := by
      refine ((continuous_projE'.comp hm).sub continuous_const).norm.continuousAt.eventually_lt
        continuousAt_const ?_
      show ‖projE' (mixV l (fun a => z₀ (Sum.inl a)) (fun a => z₀ (Sum.inr a))) - v₀‖ < G.ρ
      rw [hz₀m, hpv₀, sub_self, norm_zero]; exact hρ
    have e3 : ∀ᶠ z in 𝓝 z₀, eval (fun a => z (Sum.inl a)) K.D ≠ 0 :=
      ((MvPolynomial.continuous_eval _).comp hx).continuousAt.eventually_ne (by
        simpa [hz₀x] using hD₀)
    have e4 : ∀ᶠ z in 𝓝 z₀,
        eval (mixV l (fun a => z (Sum.inl a)) (fun a => z (Sum.inr a))) K.D ≠ 0 :=
      ((MvPolynomial.continuous_eval _).comp hm).continuousAt.eventually_ne (by
        simpa [hz₀m] using hD₀)
    obtain ⟨U, hU, hUo, hz₀U⟩ := mem_nhds_iff.1 (e1.and (e2.and (e3.and e4)))
    obtain ⟨z, hzU, hzQ⟩ := (dense_eval_ne_zero hQ0).inter_open_nonempty U hUo ⟨z₀, hz₀U⟩
    obtain ⟨f1, f2, f3, f4⟩ := hU hzU
    apply hzQ
    set x := fun a => z (Sum.inl a)
    set y := fun a => z (Sum.inr a)
    have hmix : projE' (mixV l x y) = mixV l (projE' x) (projE' y) := projE'_mixV l x y
    have h := hloc l (projE' x) (projE' (mixV l x y)) (S3.projE'_mem x) (S3.projE'_mem _) f1 f2
      (fun a ha => by rw [hmix]; simp [mixV, ha])
    simp only [Resp.F, hRdef, K.N_inv, K.D_inv] at h
    rw [hQev]
    rw [div_eq_div_iff f3 f4] at h
    linear_combination h
  -- the generic set
  refine ⟨rename Sum.inl K.g * aeval (mixSubQ l) K.g,
    mul_ne_zero ((rename_injective _ Sum.inl_injective).ne_iff' (map_zero _) |>.2 K.g_ne)
      (mixSubQ_ne K.g_ne), ?_⟩
  intro z hz κ κ' hκ hκ'
  simp only [map_mul, mul_ne_zero_iff, eval_rename, eval_mixSubQ] at hz
  obtain ⟨hgx, hgm⟩ := hz
  set x := fun a => z (Sum.inl a)
  set y := fun a => z (Sum.inr a)
  have hx' : z ∘ Sum.inl = x := rfl
  rw [hx'] at hgx
  obtain ⟨hDx, hJx, hKx⟩ := K.spec x hgx
  obtain ⟨hDm, hJm, hKm⟩ := K.spec _ hgm
  have e' := kappa_unique h₁ h₂ h₃ (dot_contract_self T _) hJx hκ' hKx
  have e := kappa_unique h₁ h₂ h₃ (dot_contract_self T _) hJm hκ hKm
  rw [e, e']
  simp only [neg_inj]
  have hQz := congrArg (eval z) hQ
  rw [hQev, map_zero] at hQz
  rw [div_eq_div_iff hDm hDx]
  linear_combination -hQz

end Circle.QC
