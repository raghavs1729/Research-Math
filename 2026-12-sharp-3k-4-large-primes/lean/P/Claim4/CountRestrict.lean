import P.Claim4.LeafCore
import P.Claim4.Supplement

/-!
# `count`, step (c), core: the radical of a maximal combination lies in `E` when `g > b_E`

Paper Lemma simrestrict (w1-second.tex), last sentence, and Prop. gbE: at a point `(x, p)` with the two maximal-rank
conditions and the response-leaf facts, with `dim H' = dim H + 1` (`H' = ker M₀`, `H = ker ι_x S|_E`), every
combination `β` of second forms of the simultaneous test with directions in `pairsG` restricts on `H` to a combination
of second forms of `S|_E` (`isSecond_restrict`, the `J`-terms vanish on `E`), of rank `≤ b_E`; if `rank β > b_E`, the
radical of `β` lies in `H ⊆ E` (`radical_le_of_rank_lt`): `Trio.rad_mem_zeroSum`.
-/

open Module Claim4 CommutingOps

noncomputable section

namespace Circle.Trio

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F] {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)

/-- **the radical of a maximal combination lies in `E`** -/
theorem rad_mem_zeroSum (x : ESp F m₁ m₂ m₃) (p : Idx m₁ m₂ m₃ → F) (hmaxE : IsMaxPoint T.famE x)
    (hmaxG : IsMaxPoint T.simFamily (x, p)) (hleaf : T.LeafAt x)
    (hdim : finrank F (LinearMap.ker (T.simFamily (x, p))) = finrank F (LinearMap.ker (T.famE x)) + 1)
    (β : LinearMap.BilinForm F (LinearMap.ker (T.simFamily (x, p))))
    (hβ : β ∈ secondSpan T.simFamily (x, p) (pairsG (F := F) (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)))
    (hlt : T.bE x < finrank F (LinearMap.range β))
    (v : LinearMap.ker (T.simFamily (x, p))) (hv : ∀ h, β h v = 0) :
    ((v : Idx m₁ m₂ m₃ → F)) ∈ (zeroSum : Submodule F _) := by
  classical
  obtain ⟨Kx, hEK, hxK, hvK⟩ := hleaf
  set S := T.Sexp (F := F)
  have hLE : ∀ ξ u : ESp F m₁ m₂ m₃, T.famE ξ u u = 0 := T.famE_alt
  have hLG : ∀ (ξ : ESp F m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → F)) u, T.simFamily ξ u u = 0 := T.simFamily_alt
  have hM0 : ∀ a b, T.simFamily (x, p) a b = tri S (x : Idx m₁ m₂ m₃ → F) a b + tri Jform p a b :=
    fun a b => rfl
  have hHH : ∀ h : LinearMap.ker (T.famE x), T.simFamily (x, p) ((h : ESp F m₁ m₂ m₃) : Idx m₁ m₂ m₃ → F) = 0 := by
    intro h
    refine LinearMap.ext fun z => ?_
    obtain ⟨e, he, k, hk, rfl⟩ := Submodule.mem_sup.1 (hEK ▸ Submodule.mem_top : z ∈ zeroSum ⊔ Kx)
    have h1 : tri S (x : Idx m₁ m₂ m₃ → F) (h : ESp F m₁ m₂ m₃) e = 0 :=
      LinearMap.congr_fun (LinearMap.mem_ker.1 h.2) ⟨e, he⟩
    have h2 : tri S (x : Idx m₁ m₂ m₃ → F) (h : ESp F m₁ m₂ m₃) k = 0 :=
      hxK _ (h : ESp F m₁ m₂ m₃).2 k hk
    rw [LinearMap.zero_apply, map_add, hM0, hM0, h1, h2, tri_Jform_zeroSum p (h : ESp F m₁ m₂ m₃).2,
      tri_Jform_zeroSum p (h : ESp F m₁ m₂ m₃).2]
    ring
  let ι : LinearMap.ker (T.famE x) →ₗ[F] LinearMap.ker (T.simFamily (x, p)) :=
    { toFun := fun h => ⟨((h : ESp F m₁ m₂ m₃) : Idx m₁ m₂ m₃ → F), LinearMap.mem_ker.2 (hHH h)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hιE : ∀ h, ((ι h : LinearMap.ker (T.simFamily (x, p))) : Idx m₁ m₂ m₃ → F) ∈ (zeroSum : Submodule F _) :=
    fun h => (h : ESp F m₁ m₂ m₃).2
  have hι : Function.Injective ι := fun h h' e => by
    have := congrArg (fun z : LinearMap.ker (T.simFamily (x, p)) => (z : Idx m₁ m₂ m₃ → F)) e
    exact Subtype.ext (Subtype.ext this)
  -- generators restrict
  have hgen : ∀ (v v' : ESp F m₁ m₂ m₃) (w w' : Idx m₁ m₂ m₃ → F), ∀ β, IsSecond T.famE x v v' β →
      ∀ β', IsSecond T.simFamily (x, p) (v, w) (v', w') β' → β = β'.compl₁₂ ι ι := by
    intro v v' w w' β hβ β' hβ'
    obtain ⟨wE, hwE⟩ := exists_response hLE hmaxE
    obtain ⟨wR, hw⟩ := exists_response hLG hmaxG
    ext h l
    rw [LinearMap.compl₁₂_apply, hβ h l _ _ (hwE v h) (hwE v' l),
      hβ' (ι h) (ι l) _ _ (hw (v, w) (ι h)) (hw (v', w') (ι l))]
    have hH : ∀ h : LinearMap.ker (T.famE x), ∀ e ∈ (zeroSum : Submodule F _),
        tri S (x : Idx m₁ m₂ m₃ → F) ((h : ESp F m₁ m₂ m₃) : Idx m₁ m₂ m₃ → F) e = 0 :=
      fun h e he => LinearMap.congr_fun (LinearMap.mem_ker.1 h.2) ⟨e, he⟩
    have key := second_eq_restrict (T.simFamily (x, p)) (hLG (x, p)) hEK
      (fun e he k hk => by rw [hM0, hxK e he k hk, tri_Jform_zeroSum p he]; ring)
      (T.simFamily (v, w) ((ι h : _) : Idx m₁ m₂ m₃ → F))
      (T.simFamily (v', w') ((ι l : _) : Idx m₁ m₂ m₃ → F))
      (fun k hk => by
        rw [simFamily_apply, tri_Jform_zeroSum w (hιE h), add_zero]
        exact hvK _ v.2 _ (h : ESp F m₁ m₂ m₃).2 (hH h) k hk)
      (fun k hk => by
        rw [simFamily_apply, tri_Jform_zeroSum w' (hιE l), add_zero]
        exact hvK _ v'.2 _ (l : ESp F m₁ m₂ m₃).2 (hH l) k hk)
      (hw (v, w) (ι h)) (hw (v', w') (ι l)) (wE v h).2 (wE v' l).2
      (fun e he => by
        have := LinearMap.congr_fun (hwE v h) ⟨e, he⟩
        rw [hM0, tri_Jform_zeroSum p (wE v h).2, add_zero, simFamily_apply,
          tri_Jform_zeroSum w (hιE h), add_zero]
        exact this)
      (fun e he => by
        have := LinearMap.congr_fun (hwE v' l) ⟨e, he⟩
        rw [hM0, tri_Jform_zeroSum p (wE v' l).2, add_zero, simFamily_apply,
          tri_Jform_zeroSum w' (hιE l), add_zero]
        exact this)
    rw [key, hM0, tri_Jform_zeroSum p (wE v h).2, add_zero]
    rfl
  -- the span restricts
  have hspan : ∀ γ' : LinearMap.BilinForm F (LinearMap.ker (T.simFamily (x, p))),
      γ' ∈ secondSpan T.simFamily (x, p) (pairsG (F := F) (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) →
      γ'.compl₁₂ ι ι ∈ secondSpan T.famE x (pairsE (F := F) (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) := by
    intro γ' hγ'
    induction hγ' using Submodule.span_induction with
    | mem β' hβ' =>
      obtain ⟨⟨⟨v, w⟩, ⟨v', w'⟩⟩, ⟨l, hv, -, hv', -⟩, hβ'⟩ := hβ'
      obtain ⟨β, hβ⟩ := exists_isSecond hLE hmaxE v v'
      rw [← hgen v v' w w' β hβ β' hβ']
      exact Submodule.subset_span ⟨(v, v'), ⟨l, hv, hv'⟩, hβ⟩
    | zero => exact (show (0 : LinearMap.BilinForm F (LinearMap.ker (T.simFamily (x, p)))).compl₁₂ ι ι = 0 by
        ext; rfl) ▸ Submodule.zero_mem _
    | add β γ _ _ h1 h2 =>
      rw [show (β + γ).compl₁₂ ι ι = β.compl₁₂ ι ι + γ.compl₁₂ ι ι by ext; rfl]
      exact Submodule.add_mem _ h1 h2
    | smul c β _ h1 =>
      rw [show (c • β).compl₁₂ ι ι = c • β.compl₁₂ ι ι by ext; rfl]
      exact Submodule.smul_mem _ c h1
  -- the radical
  have hsymm : β.IsRefl := fun a b h => (secondSpan_symm hLG hmaxG hβ b a).trans h
  set H := LinearMap.range ι
  have hfH : finrank F H = finrank F (LinearMap.ker (T.famE x)) := LinearMap.finrank_range_of_inj hι
  have hdimT : finrank F (⊤ : Submodule F (LinearMap.ker (T.simFamily (x, p)))) = finrank F H + 1 := by
    rw [finrank_top, hfH]; exact hdim
  have hrkTop : Claim4.rankOn β ⊤ = finrank F (LinearMap.range β) := by
    have hrad : Claim4.rad β ⊤ = LinearMap.ker β := by
      ext v
      simp only [Claim4.rad, Submodule.mem_inf, Submodule.mem_top, true_and, LinearMap.BilinForm.mem_orthogonal_iff,
        LinearMap.mem_ker]
      constructor
      · intro hv; exact LinearMap.ext fun u => hsymm _ _ (hv u trivial)
      · intro hv u _; exact hsymm v u (LinearMap.congr_fun hv u)
    have := LinearMap.finrank_range_add_finrank_ker β
    unfold Claim4.rankOn
    rw [hrad, finrank_top]
    omega
  have hrkH : Claim4.rankOn β H ≤ T.bE x := by
    rw [Claim4.rankOn_eq_finrank_range β hsymm]
    set eH := LinearEquiv.ofInjective ι hι
    have e : restrictForm β H = (Dual.transpose (R := F) eH.symm.toLinearMap) ∘ₗ (β.compl₁₂ ι ι) ∘ₗ
        eH.symm.toLinearMap := by
      ext u v
      simp only [restrictForm, LinearMap.coe_comp, Function.comp_apply, LinearMap.domRestrict₁₂_apply,
        Dual.transpose_apply, LinearEquiv.coe_coe, LinearMap.compl₁₂_apply]
      have h1 : ∀ u : H, ι (eH.symm u) = (u : LinearMap.ker (T.simFamily (x, p))) := fun u =>
        (LinearEquiv.ofInjective_apply (f := ι) (h := hι) (eH.symm u)).symm.trans (congrArg Subtype.val (eH.apply_symm_apply u))
      rw [h1, h1]
    rw [e, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
    refine (Submodule.finrank_map_le _ _).trans ?_
    exact le_bMax _ _ _ (hspan β hβ)
  have hrad := radical_le_of_rank_lt β hsymm le_top hdimT (lt_of_le_of_lt hrkH (hrkTop ▸ hlt))
  have hvrad : v ∈ Claim4.rad β ⊤ := ⟨Submodule.mem_top, fun u _ => hv u⟩
  obtain ⟨h, rfl⟩ := hrad hvrad
  exact (h : ESp F m₁ m₂ m₃).2

end Circle.Trio
