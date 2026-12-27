import P.Claim4.Alt
import P.Claim4.Restrict

/-!
# `g ≥ b_E` at any point, from the response-leaf facts (secondsections.md l.57–67)

Over any field `F` of characteristic zero, at `x ∈ E`, `p ∈ D`: if `ι_x S|_E` has maximal rank among the
`ι_v S|_E` and `M₀ = ι_x S + ι_p J` has maximal rank in the family `(v, w) ↦ ι_v S + ι_w J`, and a subspace `K_x`
satisfies `D = E + K_x`, `S(x, E, K_x) = 0`, `S(v, H, K_x) = 0` (`v ∈ E`, `H = ker ι_x S|_E`), then
`b_E(x) ≤ g(x, p)` (`Trio.bE_le_gNum`).

Proof (l.57–67): `H ⊆ H' = ker M₀`; each second form of `S|_E` in directions `v, v'` is the restriction to `H` of the
second form of the simultaneous test in the directions `(v, 0), (v', 0)` (`second_eq_restrict`: responses can be
computed by testing on `E` because `D = E + K_x` and everything vanishes on `K_x`); restriction does not raise rank.
-/

open Module Claim4 CommutingOps

noncomputable section

namespace Circle.Trio

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F] {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)

/-- the family of `b_E` -/
abbrev famE : ESp F m₁ m₂ m₃ →ₗ[F] ESp F m₁ m₂ m₃ →ₗ[F] ESp F m₁ m₂ m₃ →ₗ[F] F :=
  triOn (tri (T.Sexp (F := F))) zeroSum

omit [CharZero F] in
theorem famE_apply (v a b : ESp F m₁ m₂ m₃) :
    T.famE v a b = tri (T.Sexp (F := F)) (v : Idx m₁ m₂ m₃ → F) a b := rfl

omit [CharZero F] in
theorem simFamily_apply (v : ESp F m₁ m₂ m₃) (w a b : Idx m₁ m₂ m₃ → F) :
    T.simFamily (v, w) a b = tri (T.Sexp (F := F)) (v : Idx m₁ m₂ m₃ → F) a b + tri Jform w a b := rfl

theorem famE_alt (v a : ESp F m₁ m₂ m₃) : T.famE v a a = 0 := by
  rw [famE_apply]; exact tri_altExtend_self₂₃ _ _ _

theorem simFamily_alt (ξ : ESp F m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → F)) (a : Idx m₁ m₂ m₃ → F) :
    T.simFamily ξ a a = 0 := by
  rw [simFamily_apply, Sexp, Jform, tri_altExtend_self₂₃, tri_altExtend_self₂₃, add_zero]

/-- the response-leaf facts at `x` -/
def LeafAt (x : ESp F m₁ m₂ m₃) : Prop :=
  ∃ Kx : Submodule F (Idx m₁ m₂ m₃ → F),
    zeroSum ⊔ Kx = ⊤ ∧
    (∀ e ∈ (zeroSum : Submodule F _), ∀ k ∈ Kx, tri (T.Sexp (F := F)) (x : Idx m₁ m₂ m₃ → F) e k = 0) ∧
    ∀ v ∈ (zeroSum : Submodule F _), ∀ h ∈ (zeroSum : Submodule F _),
      (∀ e ∈ (zeroSum : Submodule F _), tri (T.Sexp (F := F)) (x : Idx m₁ m₂ m₃ → F) h e = 0) →
      ∀ k ∈ Kx, tri (T.Sexp (F := F)) v h k = 0

/-- **l.57–67**: `b_E ≤ g` at a point satisfying the leaf facts and the two maximal-rank conditions -/
theorem bE_le_gNum (x : ESp F m₁ m₂ m₃) (p : Idx m₁ m₂ m₃ → F) (hmaxE : IsMaxPoint T.famE x)
    (hmaxG : IsMaxPoint T.simFamily (x, p)) (hleaf : T.LeafAt x) : T.bE x ≤ T.gNum x p := by
  obtain ⟨Kx, hEK, hxK, hvK⟩ := hleaf
  set S := T.Sexp (F := F)
  set ξ₀ : ESp F m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → F) := (x, p)
  have hLE : ∀ ξ u : ESp F m₁ m₂ m₃, T.famE ξ u u = 0 := T.famE_alt
  have hLG : ∀ (ξ : ESp F m₁ m₂ m₃ × (Idx m₁ m₂ m₃ → F)) u, T.simFamily ξ u u = 0 := T.simFamily_alt
  -- `M₀`
  have hM0 : ∀ a b, T.simFamily ξ₀ a b = tri S (x : Idx m₁ m₂ m₃ → F) a b + tri Jform p a b :=
    fun a b => rfl
  -- `H ⊆ H'`
  have hHH : ∀ h : LinearMap.ker (T.famE x), T.simFamily ξ₀ ((h : ESp F m₁ m₂ m₃) : Idx m₁ m₂ m₃ → F) = 0 := by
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
  let ι : LinearMap.ker (T.famE x) →ₗ[F] LinearMap.ker (T.simFamily ξ₀) :=
    { toFun := fun h => ⟨((h : ESp F m₁ m₂ m₃) : Idx m₁ m₂ m₃ → F), LinearMap.mem_ker.2 (hHH h)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- generators
  have hgen : ∀ v v' : ESp F m₁ m₂ m₃, ∀ β, IsSecond T.famE x v v' β →
      ∀ β', IsSecond T.simFamily ξ₀ (v, 0) (v', 0) β' → β = β'.compl₁₂ ι ι := by
    intro v v' β hβ β' hβ'
    obtain ⟨wE, hwE⟩ := exists_response hLE hmaxE
    obtain ⟨w, hw⟩ := exists_response hLG hmaxG
    ext h l
    rw [LinearMap.compl₁₂_apply, hβ h l _ _ (hwE v h) (hwE v' l),
      hβ' (ι h) (ι l) _ _ (hw (v, 0) (ι h)) (hw (v', 0) (ι l))]
    have hH : ∀ h : LinearMap.ker (T.famE x), ∀ e ∈ (zeroSum : Submodule F _),
        tri S (x : Idx m₁ m₂ m₃ → F) ((h : ESp F m₁ m₂ m₃) : Idx m₁ m₂ m₃ → F) e = 0 :=
      fun h e he => LinearMap.congr_fun (LinearMap.mem_ker.1 h.2) ⟨e, he⟩
    have key := second_eq_restrict (T.simFamily ξ₀) (hLG ξ₀) hEK
      (fun e he k hk => by rw [hM0, hxK e he k hk, tri_Jform_zeroSum p he]; ring)
      (T.simFamily (v, 0) ((ι h : _) : Idx m₁ m₂ m₃ → F))
      (T.simFamily (v', 0) ((ι l : _) : Idx m₁ m₂ m₃ → F))
      (fun k hk => by
        rw [simFamily_apply, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, add_zero]
        exact hvK _ v.2 _ (h : ESp F m₁ m₂ m₃).2 (hH h) k hk)
      (fun k hk => by
        rw [simFamily_apply, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, add_zero]
        exact hvK _ v'.2 _ (l : ESp F m₁ m₂ m₃).2 (hH l) k hk)
      (hw (v, 0) (ι h)) (hw (v', 0) (ι l)) (wE v h).2 (wE v' l).2
      (fun e he => by
        have := LinearMap.congr_fun (hwE v h) ⟨e, he⟩
        rw [hM0, tri_Jform_zeroSum p (wE v h).2, add_zero, simFamily_apply, map_zero, LinearMap.zero_apply,
          LinearMap.zero_apply, add_zero]
        exact this)
      (fun e he => by
        have := LinearMap.congr_fun (hwE v' l) ⟨e, he⟩
        rw [hM0, tri_Jform_zeroSum p (wE v' l).2, add_zero, simFamily_apply, map_zero, LinearMap.zero_apply,
          LinearMap.zero_apply, add_zero]
        exact this)
    rw [key, hM0, tri_Jform_zeroSum p (wE v h).2, add_zero]
    rfl
  -- the span
  have hspan : ∀ γ : LinearMap.BilinForm F (LinearMap.ker (T.famE x)),
      γ ∈ secondSpan T.famE x (pairsE (F := F) (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) →
      ∃ γ' : LinearMap.BilinForm F (LinearMap.ker (T.simFamily ξ₀)),
        γ' ∈ secondSpan T.simFamily ξ₀ (pairsG (F := F) (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) ∧
        γ = γ'.compl₁₂ ι ι := by
    intro γ hγ
    induction hγ using Submodule.span_induction with
    | mem β hβ =>
      obtain ⟨⟨v, v'⟩, ⟨l, hv, hv'⟩, hβ⟩ := hβ
      obtain ⟨β', hβ'⟩ := exists_isSecond hLG hmaxG ((v, 0) : ESp F m₁ m₂ m₃ × _) (v', 0)
      refine ⟨β', Submodule.subset_span ⟨((v, 0), (v', 0)), ⟨l, hv, (onList l).zero_mem, hv',
        (onList l).zero_mem⟩, hβ'⟩, hgen v v' β hβ β' hβ'⟩
    | zero => exact ⟨0, Submodule.zero_mem _, by ext; rfl⟩
    | add β γ _ _ h1 h2 =>
      obtain ⟨β', hβ', rfl⟩ := h1
      obtain ⟨γ', hγ', rfl⟩ := h2
      exact ⟨β' + γ', Submodule.add_mem _ hβ' hγ', by ext; rfl⟩
    | smul c β _ h1 =>
      obtain ⟨β', hβ', rfl⟩ := h1
      exact ⟨c • β', Submodule.smul_mem _ c hβ', by ext; rfl⟩
  obtain ⟨γ, hγ, hrk⟩ := exists_eq_bMax T.famE x (pairsE (F := F) (m₁ := m₁) (m₂ := m₂) (m₃ := m₃))
  obtain ⟨γ', hγ', hγe⟩ := hspan γ hγ
  have h1 : finrank F (LinearMap.range γ) ≤ finrank F (LinearMap.range γ') := by
    have hfac : γ = (Dual.transpose (R := F) ι) ∘ₗ γ' ∘ₗ ι := by
      rw [hγe]; exact LinearMap.ext fun h => LinearMap.ext fun l => rfl
    rw [hfac, LinearMap.range_comp, LinearMap.range_comp]
    exact (Submodule.finrank_map_le _ _).trans (Submodule.finrank_mono LinearMap.map_le_range)
  have h2 : finrank F (LinearMap.range γ') ≤
      Claim4.bMax T.simFamily ξ₀ (pairsG (F := F) (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) :=
    le_bMax _ _ _ hγ'
  have h3 : T.bE x = finrank F (LinearMap.range γ) := hrk.symm
  rw [h3]
  exact h1.trans h2

end Circle.Trio
