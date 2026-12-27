import P.S45.GenPointCore
import P.S45.GenPointAlg
import P.S45.GenPointRed
import P.S45.GaussFibre
import P.S45.GraphAlg

/-!
# S45/GenPointGlue — B6: a generic graph point (assembly)

* `exists_generic_u`: `∃ u ∈ K_{s₀}`, `ν_i(u) = 0`, an index `a₀` of list `i`, and a left inverse of the Jacobian
  `(∂_b u_l)` on the coordinates `l ≠ a₀` of list `i` (`core_vanish` + `IsProjEq` + `clear_denominators` give the
  hypothesis of `GenPoint.exists_generic_point`).
* `submersion_of_leftInverse`: (Y3b) from (Y3a) and such a left inverse (dimension count in `ker n_i`).

Source: w2-a7.tex `prop:w2-sep` (a) l.757–760; w3-norm.tex l.214–215.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

open S3 GenPoint

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

set_option maxHeartbeats 2000000 in
/-- **a generic point of `K_{s₀} ∩ ker ν_i`** -/
theorem exists_generic_u (hU : UnitaryRankBound) (hstrip : StripTheorem)
    (MM : MatchedMinimum m₁ m₂ m₃) (S3d : S3Data MM.T) (hsep : S3.G16.ChartSep S3d.G)
    (hR2 : twoR MM.T = twoK MM.T + 2) {ED : EigenData MM.T} {sℓ s₀ : Fin ED.n}
    (hGP : S3.GPt.GraphPt MM S3d ED sℓ) (hs₀ : s₀ ∈ S3.O15.orbitSet ED sℓ)
    (N : DistNormal ED s₀) (i : Fin 3)
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} (hDx : PdExt Dx) :
    ∃ u ∈ jointSpace 𝕂 MM.T (ED.lam s₀), nvec N.ν u i = 0 ∧ ∃ a₀ : Idx m₁ m₂ m₃, listOf a₀ = i ∧
      ∃ vv : Kap i a₀ → Idx m₁ m₂ m₃ → 𝕂, ∀ l l' : Kap i a₀,
        ∑ b, vv l b * Dx b (u l'.1) = if l = l' then 1 else 0 := by
  classical
  obtain ⟨r, uu, huK, huν, hcore⟩ := core_vanish hU hstrip MM S3d S3d.G S3d.hG hsep hR2 hGP hs₀ N i
  have hG := S3d.hG
  obtain ⟨hproj, hirr, -⟩ := S3d.hf i
  have hf0 : S3d.f i ≠ 0 := hirr.ne_zero
  -- a variable of list `i` occurring in `f_i`
  obtain ⟨a₀, ha₀, hdeg⟩ := exists_var_of_vanish i hf0 hproj.1
    (Z := (fun s : ℝ => Complex.exp (s : ℂ)) '' Set.Ioo 0 S3d.G.ε)
    ((Set.Ioo_infinite hG.2.1).image fun s _ s' _ h => by
      have h2 : ((Real.exp s : ℝ) : ℂ) = ((Real.exp s' : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp, Complex.ofReal_exp]; exact h
      exact Real.exp_injective (Complex.ofReal_injective h2))
    (by
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨fun a => Complex.exp ((s : ℂ) * (MM.T.startOf a : ℂ)) * S3d.G.y (s : ℂ) S3d.G.v₀ a, ?_⟩
      refine (hproj.2 _ hproj.1).2 dvd_rfl _ ⟨(s : ℂ), S3d.G.v₀, ?_, ?_, hG.1, ?_, rfl⟩
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.1
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.2
      · rw [sub_self, norm_zero]; exact hG.2.2.1)
  -- the hypothesis of `exists_generic_point`
  have H : ∀ P : MvPolynomial (Kap i a₀) (Nz m₁ m₂ m₃), P ≠ 0 →
      ∃ c : Fin r → ℂ, aeval (fun l : Kap i a₀ => ∑ j, algebraMap ℂ 𝕂 (c j) * uu j l.1) P ≠ 0 := by
    intro P hP
    by_contra hcon
    have hcon' : ∀ c : Fin r → ℂ,
        aeval (fun l : Kap i a₀ => ∑ j, algebraMap ℂ 𝕂 (c j) * uu j l.1) P = 0 := fun c => by
      by_contra h; exact hcon ⟨c, h⟩
    obtain ⟨F, hF0, hFl, hFdeg, d, hFev⟩ := clear_denominators hDx i a₀ P hP
    have hv := hcore F hFl (fun c => by
      have := hFev (fun a => ∑ j, algebraMap ℂ 𝕂 (c j) * uu j a)
      rw [hcon' c, mul_zero] at this
      exact this)
    have hdvd : S3d.f i ∣ F := (hproj.2 F hFl).1 (fun pt hpt => by
      obtain ⟨t, v, h1, h2, h3, h4, rfl⟩ := hpt
      exact hv t v ⟨h1, h2, h3, h4⟩)
    obtain ⟨g, rfl⟩ := hdvd
    have hg0 : g ≠ 0 := right_ne_zero_of_mul hF0
    rw [degreeOf_mul_eq hf0 hg0] at hFdeg
    omega
  obtain ⟨θ, v, hθ⟩ := GenPoint.exists_generic_point (Nz m₁ m₂ m₃) Dx (fun b c hc => Dx_Nz hDx b c hc)
    (fun a => xBar a) (fun b c => by rw [pd_x hDx]; exact if_congr eq_comm rfl rfl)
    (Sep.isAlgebraic_adjoin_xBar (Nz m₁ m₂ m₃) (fun c => algebraMap_mem_Nz c) zBar_mem_Nz)
    (Fintype.card_subtype_le _) (fun j l => uu j l.1) H
  refine ⟨fun a => ∑ j, θ j * uu j a, ?_, ?_, a₀, ha₀, v, hθ⟩
  · have e : (fun a => ∑ j, θ j * uu j a) = ∑ j, θ j • uu j := by
      funext a; simp [Finset.sum_apply]
    rw [e]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (huK j)
  · simp only [nvec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h := huν j
    simp only [nvec] at h
    calc ∑ a, N.ν i a * (θ j * uu j a) = θ j * ∑ a, N.ν i a * uu j a := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      _ = 0 := by rw [h, mul_zero]

/-- **(Y3b) from (Y3a) and a left inverse of the Jacobian on the coordinates `≠ a₀` of list `i`**: the image of
`v ↦ d_v y` lies in `ker n_i` (dimension `m_i − 1`) and maps onto `K̄^{Kap i a₀}` -/
theorem submersion_of_leftInverse {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}
    (i : Fin 3) (n y : Idx m₁ m₂ m₃ → 𝕂) (e : Idx m₁ m₂ m₃) (hel : listOf e = i) (hne : n e = 1)
    (hyl : y = Circle.listPart i y) (hY3a : ∀ b, ∑ a, n a * Dx b (y a) = 0)
    (a₀ : Idx m₁ m₂ m₃) (ha₀ : listOf a₀ = i) (vv : Kap i a₀ → Idx m₁ m₂ m₃ → 𝕂)
    (hvv : ∀ l l' : Kap i a₀, ∑ b, vv l b * Dx b (y l'.1) = if l = l' then 1 else 0) :
    ∀ u : Idx m₁ m₂ m₃ → 𝕂, u = Circle.listPart i u → ∑ a, n a * u a = 0 →
      ∃ v : Idx m₁ m₂ m₃ → 𝕂, ∀ a, dDir Dx v (y a) = u a := by
  classical
  -- the Jacobian map and the two subspaces
  let Λ : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] (Idx m₁ m₂ m₃ → 𝕂) :=
    { toFun := fun v a => ∑ b, v b * Dx b (y a)
      map_add' := fun v w => by funext a; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        funext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  let nL : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] 𝕂 :=
    { toFun := fun u => ∑ a, n a * u a
      map_add' := fun u w => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring }
  let offL : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] ({a : Idx m₁ m₂ m₃ // listOf a ≠ i} → 𝕂) :=
    { toFun := fun u a => u a.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Hs : Submodule 𝕂 (Idx m₁ m₂ m₃ → 𝕂) := LinearMap.ker nL ⊓ LinearMap.ker offL
  have hΛH : LinearMap.range Λ ≤ Hs := by
    rintro _ ⟨v, rfl⟩
    refine ⟨?_, ?_⟩
    · show ∑ a, n a * ∑ b, v b * Dx b (y a) = 0
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      calc ∑ a, n a * (v b * Dx b (y a)) = v b * ∑ a, n a * Dx b (y a) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        _ = 0 := by rw [hY3a b, mul_zero]
    · funext a
      show ∑ b, v b * Dx b (y a.1) = 0
      have h0 := (Circle.S45.Sep.eq_listPart_iff.1 hyl) a.1 a.2
      simp only [h0, map_zero, mul_zero, Finset.sum_const_zero]
  -- the restriction to `Kap i a₀`
  let resL : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] (Kap i a₀ → 𝕂) :=
    { toFun := fun u l => u l.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hres_inj : ∀ u ∈ Hs, resL u = 0 → nL (Pi.single a₀ 1) ≠ 0 ∨ True := fun _ _ _ => Or.inr trivial
  -- dimension count
  have hsurj : Function.Surjective (resL.comp Λ) := by
    intro t
    refine ⟨fun b => ∑ l, t l * vv l b, ?_⟩
    funext l'
    show ∑ b, (∑ l, t l * vv l b) * Dx b (y l'.1) = t l'
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ l, ∑ b, t l * vv l b * Dx b (y l'.1) = ∑ l, t l * ∑ b, vv l b * Dx b (y l'.1) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      _ = t l' := by simp [hvv]
  have hrk1 : Fintype.card (Kap i a₀) ≤ Module.finrank 𝕂 (LinearMap.range Λ) := by
    have h1 : Function.Surjective ((resL.domRestrict (LinearMap.range Λ))) := by
      intro t
      obtain ⟨v, hv⟩ := hsurj t
      exact ⟨⟨Λ v, v, rfl⟩, hv⟩
    have := LinearMap.finrank_le_finrank_of_surjective h1  -- finrank target ≤ finrank source
    simpa using this
  -- `Hs` embeds into `K̄^{Kap i a₀} × …`: its dimension is at most `card (Kap i a₀)`
  have hrk2 : Module.finrank 𝕂 Hs ≤ Fintype.card (Kap i a₀) := by
    by_cases hna : n a₀ = 0
    · -- then `e ≠ a₀`; `u ↦ (u_l)_{l ≠ a₀, l ≠ e}, u_{a₀}` is injective on `Hs`
      have hea : e ≠ a₀ := fun h => by rw [h, hna] at hne; exact zero_ne_one hne
      let φ : Hs →ₗ[𝕂] (Kap i a₀ → 𝕂) :=
        { toFun := fun u l => if l.1 = e then (u : Idx m₁ m₂ m₃ → 𝕂) a₀ else (u : Idx m₁ m₂ m₃ → 𝕂) l.1
          map_add' := fun u w => by funext l; simp only [Submodule.coe_add, Pi.add_apply]; split_ifs <;> rfl
          map_smul' := fun c u => by
            funext l; simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl }
      have hφ : Function.Injective φ := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro u hu
        have hval : ∀ a, a ≠ e → (u : Idx m₁ m₂ m₃ → 𝕂) a = 0 := by
          intro a hae
          by_cases hl : listOf a = i
          · by_cases ha : a = a₀
            · have := congrFun hu ⟨e, hel, hea⟩
              simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, if_true, Pi.zero_apply] at this
              rw [ha]; exact this
            · have := congrFun hu ⟨a, hl, ha⟩
              simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, if_neg hae, Pi.zero_apply] at this
              exact this
          · exact congrFun u.2.2 ⟨a, hl⟩
        have hn0 : ∑ a, n a * (u : Idx m₁ m₂ m₃ → 𝕂) a = 0 := u.2.1
        rw [Finset.sum_eq_single e (fun a _ ha => by rw [hval a ha, mul_zero])
          (fun h => absurd (Finset.mem_univ _) h), hne, one_mul] at hn0
        refine Subtype.ext (funext fun a => ?_)
        by_cases hae : a = e
        · rw [hae]; exact hn0
        · exact hval a hae
      have := LinearMap.finrank_le_finrank_of_injective hφ
      simpa using this
    · -- `n a₀ ≠ 0`: the restriction to `Kap i a₀` is injective on `Hs`
      let φ : Hs →ₗ[𝕂] (Kap i a₀ → 𝕂) := resL.domRestrict Hs
      have hφ : Function.Injective φ := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro u hu
        have hval : ∀ a, a ≠ a₀ → (u : Idx m₁ m₂ m₃ → 𝕂) a = 0 := by
          intro a ha
          by_cases hl : listOf a = i
          · exact congrFun hu ⟨a, hl, ha⟩
          · exact congrFun u.2.2 ⟨a, hl⟩
        have hn0 : ∑ a, n a * (u : Idx m₁ m₂ m₃ → 𝕂) a = 0 := u.2.1
        rw [Finset.sum_eq_single a₀ (fun a _ ha => by rw [hval a ha, mul_zero])
          (fun h => absurd (Finset.mem_univ _) h)] at hn0
        refine Subtype.ext (funext fun a => ?_)
        by_cases ha : a = a₀
        · rw [ha]; exact (mul_eq_zero.1 hn0).resolve_left hna
        · exact hval a ha
      have := LinearMap.finrank_le_finrank_of_injective hφ
      simpa using this
  have heq : LinearMap.range Λ = Hs :=
    Submodule.eq_of_le_of_finrank_le hΛH (hrk2.trans hrk1)
  intro u hul hun
  have huH : u ∈ Hs := by
    refine ⟨hun, ?_⟩
    funext a
    exact (Circle.S45.Sep.eq_listPart_iff.1 hul) a.1 a.2
  rw [← heq] at huH
  obtain ⟨v, hv⟩ := huH
  exact ⟨v, fun a => congrFun hv a⟩

end S45

end Circle
