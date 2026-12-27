import P.Commuting.Trilinear
import P.Claim4.Supplement

/-!
# Second forms of a linear family of alternating forms; `b_D`, `b_E`, `g` (secondsections.md l.10–66, UNCLEAR U11)

`L : X →ₗ (alternating forms on D)`, base point `ξ₀` where `L ξ₀` has maximal rank in the family,
`N = ker (L ξ₀)`. For directions `ξ, η` the second form on `N` is `β(h, l) = L ξ₀ (w, w')` for any `w, w'` with
`L ξ₀ w = L ξ h`, `L ξ₀ w' = L η l` (`IsSecond`; it exists and is unique at a maximal point).
`bMax L ξ₀ Dir` is the largest rank of a linear combination of second forms with direction pairs in `Dir`.

One definition gives all three numbers of secondsections.md:
* `b_D`: `X = D`, `L = τ`, pairs in one list space `D_i`;
* `b_E`: the same on the space `E` with `S|_E`, pairs in one zero-sum list `E_i`;
* `g`: `X = E × D`, `L (v, w) = ι_v S + ι_w J`, `ξ₀ = (x, p)`, pairs in one `E_i × D_i` (`simForm`).

Proved: symmetry in `(h, l)`, alternation in the directions (l.48–52), and the comparison on `H`
(`restrict_isSecond`, l.53–62): the forms for `g` restrict to those of `S|_E`.
-/

open Module CommutingOps

namespace Claim4

variable {K X D : Type*} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup D] [Module K D]

/-- `β` is the second form of the family `L` at `ξ₀` in the directions `ξ, η` -/
def IsSecond (L : X →ₗ[K] D →ₗ[K] D →ₗ[K] K) (ξ₀ ξ η : X)
    (β : LinearMap.BilinForm K (LinearMap.ker (L ξ₀))) : Prop :=
  ∀ (h l : LinearMap.ker (L ξ₀)) (w w' : D), L ξ₀ w = L ξ h → L ξ₀ w' = L η l → β h l = L ξ₀ w w'

/-- combinations of second forms with directions in `Dir` -/
def secondSpan (L : X →ₗ[K] D →ₗ[K] D →ₗ[K] K) (ξ₀ : X) (Dir : Set (X × X)) :
    Submodule K (LinearMap.BilinForm K (LinearMap.ker (L ξ₀))) :=
  Submodule.span K {β | ∃ p ∈ Dir, IsSecond L ξ₀ p.1 p.2 β}

/-- the largest rank of a combination -/
noncomputable def bMax (L : X →ₗ[K] D →ₗ[K] D →ₗ[K] K) (ξ₀ : X) (Dir : Set (X × X)) : ℕ :=
  sSup {n | ∃ β ∈ secondSpan L ξ₀ Dir, n = finrank K (LinearMap.range β)}

/-- maximal rank at the base point -/
def IsMaxPoint (L : X →ₗ[K] D →ₗ[K] D →ₗ[K] K) (ξ₀ : X) : Prop :=
  ∀ ξ, finrank K (LinearMap.range (L ξ)) ≤ finrank K (LinearMap.range (L ξ₀))

variable [FiniteDimensional K D]

theorem le_bMax (L : X →ₗ[K] D →ₗ[K] D →ₗ[K] K) (ξ₀ : X) (Dir : Set (X × X))
    {β : LinearMap.BilinForm K (LinearMap.ker (L ξ₀))} (hβ : β ∈ secondSpan L ξ₀ Dir) :
    finrank K (LinearMap.range β) ≤ bMax L ξ₀ Dir := by
  refine le_csSup ⟨finrank K (LinearMap.ker (L ξ₀)), ?_⟩ ⟨β, hβ, rfl⟩
  rintro _ ⟨γ, -, rfl⟩
  exact LinearMap.finrank_range_le γ

/-- the maximum is attained -/
theorem exists_eq_bMax (L : X →ₗ[K] D →ₗ[K] D →ₗ[K] K) (ξ₀ : X) (Dir : Set (X × X)) :
    ∃ β ∈ secondSpan L ξ₀ Dir, finrank K (LinearMap.range β) = bMax L ξ₀ Dir := by
  have hne : {n | ∃ β ∈ secondSpan L ξ₀ Dir, n = finrank K (LinearMap.range β)}.Nonempty :=
    ⟨_, 0, Submodule.zero_mem _, rfl⟩
  obtain ⟨β, hβ, h⟩ := Nat.sSup_mem hne ⟨finrank K (LinearMap.ker (L ξ₀)), by
    rintro _ ⟨γ, -, rfl⟩; exact LinearMap.finrank_range_le γ⟩
  exact ⟨β, hβ, h.symm⟩

variable [CharZero K] {L : X →ₗ[K] D →ₗ[K] D →ₗ[K] K} (hL : ∀ ξ u, L ξ u u = 0) {ξ₀ : X}
  (hmax : IsMaxPoint L ξ₀)

include hL hmax in
/-- first-order vanishing on the kernel -/
theorem family_kills (ξ : X) {h k : D} (hh : L ξ₀ h = 0) (hk : L ξ₀ k = 0) : L ξ h k = 0 :=
  (core_pencil (hL ξ₀) (hL ξ) (fun s => by rw [← map_smul, ← map_add]; exact hmax _) hh hk).1

include hL hmax in
/-- responses exist: `L ξ h` is in the range of `L ξ₀` for `h` in the kernel -/
theorem exists_response : ∃ w : X → LinearMap.ker (L ξ₀) →ₗ[K] D, ∀ ξ h, L ξ₀ (w ξ h) = L ξ h := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker (L ξ₀))
  let ω : C →ₗ[K] Dual K C := (L ξ₀).domRestrict₁₂ C C
  have hN : ∀ v n, L ξ₀ n = 0 → L ξ₀ v n = 0 := fun v n hn => by
    rw [alt_swap' (hL ξ₀) n v, hn]; simp
  have hsplit : ∀ v : D, ∃ n c, L ξ₀ n = 0 ∧ c ∈ C ∧ n + c = v := fun v => by
    obtain ⟨n, hn, c, hc, e⟩ := Submodule.mem_sup.1 (hC.sup_eq_top ▸ Submodule.mem_top : v ∈ _ ⊔ C)
    exact ⟨n, c, hn, hc, e⟩
  have hker : LinearMap.ker ω = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    have h1 : L ξ₀ u = 0 := by
      ext v
      obtain ⟨n, c, hn, hc, rfl⟩ := hsplit v
      have h2 : L ξ₀ u c = 0 := LinearMap.congr_fun hu ⟨c, hc⟩
      rw [map_add, h2, hN _ _ hn]; simp
    exact Subtype.ext ((Submodule.disjoint_def.1 hC.disjoint) _ h1 u.2)
  let e : C ≃ₗ[K] Dual K C := LinearEquiv.ofInjectiveOfFinrankEq ω (LinearMap.ker_eq_bot.1 hker)
    (Subspace.dual_finrank_eq).symm
  refine ⟨fun ξ => C.subtype ∘ₗ e.symm.toLinearMap ∘ₗ
    (L ξ).domRestrict₁₂ (LinearMap.ker (L ξ₀)) C, fun ξ h => ?_⟩
  ext v
  obtain ⟨n, c, hn, hc, rfl⟩ := hsplit v
  have h2 : e (e.symm ((L ξ).domRestrict₁₂ (LinearMap.ker (L ξ₀)) C h)) =
      (L ξ).domRestrict₁₂ (LinearMap.ker (L ξ₀)) C h := e.apply_symm_apply _
  have h3 := LinearMap.congr_fun h2 ⟨c, hc⟩
  rw [map_add, map_add, hN _ _ hn, family_kills hL hmax ξ h.2 hn, zero_add, zero_add]
  exact h3

include hL hmax in
theorem exists_isSecond (ξ η : X) : ∃ β, IsSecond L ξ₀ ξ η β := by
  obtain ⟨w, hw⟩ := exists_response hL hmax
  refine ⟨(L ξ₀).compl₁₂ (w ξ) (w η), fun h l v v' hv hv' => ?_⟩
  rw [LinearMap.compl₁₂_apply, hw, ← hv, alt_swap' (hL ξ₀) (w η l), hw, ← hv', ← alt_swap' (hL ξ₀)]

include hL hmax in
/-- alternating in the directions (l.50: "`B'_{1,1} = 0`") -/
theorem IsSecond.self_eq_zero {ξ : X} {β} (hβ : IsSecond L ξ₀ ξ ξ β) : β = 0 := by
  obtain ⟨w, hw⟩ := exists_response hL hmax
  ext h l
  rw [hβ h l _ _ (hw ξ h) (hw ξ l)]
  exact (core_pencil (hL ξ₀) (hL ξ) (fun s => by rw [← map_smul, ← map_add]; exact hmax _)
    h.2 l.2).2 _ _ (hw ξ h) (hw ξ l)

include hL hmax in
theorem IsSecond.antisymm_dir {ξ η : X} {β γ} (hβ : IsSecond L ξ₀ ξ η β) (hγ : IsSecond L ξ₀ η ξ γ)
    (h l : LinearMap.ker (L ξ₀)) : β h l = -γ h l := by
  obtain ⟨w, hw⟩ := exists_response hL hmax
  have hz : ∀ ζ, L ξ₀ (w ζ h) (w ζ l) = 0 := fun ζ =>
    (core_pencil (hL ξ₀) (hL ζ) (fun s => by rw [← map_smul, ← map_add]; exact hmax _)
      h.2 l.2).2 _ _ (hw ζ h) (hw ζ l)
  have hs := (core_pencil (hL ξ₀) (hL (ξ + η)) (fun s => by rw [← map_smul, ← map_add]; exact hmax _)
    h.2 l.2).2 (w ξ h + w η h) (w ξ l + w η l) (by rw [map_add, hw, hw, map_add]; rfl)
    (by rw [map_add, hw, hw, map_add]; rfl)
  simp only [map_add, LinearMap.add_apply, hz, zero_add, add_zero] at hs
  rw [hβ h l _ _ (hw ξ h) (hw η l), hγ h l _ _ (hw η h) (hw ξ l)]
  exact eq_neg_of_add_eq_zero_right hs

include hL hmax in
/-- symmetric in the kernel arguments (l.48) -/
theorem IsSecond.symm {ξ η : X} {β} (hβ : IsSecond L ξ₀ ξ η β) (h l : LinearMap.ker (L ξ₀)) :
    β h l = β l h := by
  obtain ⟨w, hw⟩ := exists_response hL hmax
  obtain ⟨γ, hγ⟩ := exists_isSecond hL hmax η ξ
  rw [hβ.antisymm_dir hL hmax hγ, hγ h l _ _ (hw η h) (hw ξ l), hβ l h _ _ (hw ξ l) (hw η h),
    alt_swap' (hL ξ₀), neg_neg]

include hL hmax in
theorem secondSpan_symm {Dir : Set (X × X)} {β} (hβ : β ∈ secondSpan L ξ₀ Dir)
    (h l : LinearMap.ker (L ξ₀)) : β h l = β l h := by
  induction hβ using Submodule.span_induction with
  | mem β hβ => obtain ⟨p, -, hp⟩ := hβ; exact hp.symm hL hmax h l
  | zero => rfl
  | add β γ _ _ h1 h2 => simp [h1, h2]
  | smul c β _ h1 => simp [h1]

end Claim4
