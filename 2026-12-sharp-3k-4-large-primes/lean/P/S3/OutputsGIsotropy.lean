import P.S3.OutputsGInj
import P.Isotropic

/-!
# Circle.OGrid — Grid/Isotropy — the core of claim (2) (BLUEPRINT B2.6; minimuminputs.md l.60–69)

On `V = (ℂ³)^Ω` (as `Fin 3 → Ω → ℂ`) take `B(y, y') = Σ_{s∈Ω} det(x(s), y(s), y'(s))`.
* `triple_sum_zero`: `Σ_s f₀ f₁ f₂ = 0` for `f_l ∈ V_l` when no triple of digits sums to zero
  (character sum over the whole grid, through `Vspace_mul_mem`).
* the restricted list spaces `U` are isotropic (the inputs vanish on the run);
* the kernel contains the lines `ℂ·x(s)` (so `dim ker B ≥ |Ω|`) and every kernel vector is
  proportional to `x(s)` at each `s` (`x₀(s) ≠ 0`);
* `U ⊓ ker B` embeds into `P` by `y ↦ y₀/x₀`;
* leaf (e) `isotropic_finrank_bound` then gives `Σ|X₀| = dim U ≤ dim P + |Ω|`.
-/

open Complex Finset Pointwise Module

noncomputable section

namespace Circle.OGrid

variable (Q : ℕ) [NeZero Q]

/-- `Σ_s h(s) = 0` for `h ∈ V_Y` when `0 ∉ Y` -/
theorem sum_Vspace_eq_zero (Y0 : Finset (ZMod Q)) (h0 : (0 : ZMod Q) ∉ Y0) (h : ZMod Q → ℂ)
    (hh : h ∈ Vspace Q Y0) : ∑ s, h s = 0 := by
  obtain ⟨x, rfl⟩ := hh
  have := fourier_coeff Q Y0 x 0
  simpa [ext, h0] using this

theorem triple_sum_zero (X0 : Fin 3 → Finset (ZMod Q))
    (hav : ∀ u ∈ X0 0, ∀ v ∈ X0 1, ∀ w ∈ X0 2, u + v + w ≠ 0)
    (f₀ f₁ f₂ : ZMod Q → ℂ) (h₀ : f₀ ∈ Vspace Q (X0 0)) (h₁ : f₁ ∈ Vspace Q (X0 1))
    (h₂ : f₂ ∈ Vspace Q (X0 2)) : ∑ s, f₀ s * f₁ s * f₂ s = 0 := by
  have hm := Vspace_mul_mem Q _ _ _ _ (Vspace_mul_mem Q _ _ _ _ h₀ h₁) h₂
  apply sum_Vspace_eq_zero Q _ _ _ hm
  intro h
  obtain ⟨uv, huv, w, hw, e⟩ := Finset.mem_add.1 h
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.1 huv
  exact hav u hu v hv w hw e

/-- the determinant of three vectors of `ℂ³` -/
def det3 (a b c : Fin 3 → ℂ) : ℂ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

instance decOmega (R : ℕ) : DecidablePred (· ∈ Omega Q R) := fun s =>
  decidable_of_iff (¬ (1 ≤ s.val ∧ s.val ≤ R)) (by simp [Omega, Srun])

variable (R : ℕ) (x : Fin 3 → ZMod Q → ℂ)

/-- the form `B(y, y') = Σ_{s∈Ω} det(x(s), y(s), y'(s))` on `(ℂ³)^Ω` -/
def formB : LinearMap.BilinForm ℂ (Fin 3 → Omega Q R → ℂ) :=
  LinearMap.mk₂ ℂ (fun y y' => ∑ s : Omega Q R, det3 (fun l => x l s) (fun l => y l s)
      (fun l => y' l s))
    (fun y₁ y₂ y' => by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => by
        simp only [det3, Pi.add_apply]; ring)
    (fun c y y' => by
      rw [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by
        simp only [det3, Pi.smul_apply, smul_eq_mul]; ring)
    (fun y y₁ y₂ => by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => by
        simp only [det3, Pi.add_apply]; ring)
    (fun c y y' => by
      rw [smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by
        simp only [det3, Pi.smul_apply, smul_eq_mul]; ring)

theorem formB_apply (y y' : Fin 3 → Omega Q R → ℂ) :
    formB Q R x y y' = ∑ s : Omega Q R, det3 (fun l => x l s) (fun l => y l s)
      (fun l => y' l s) := rfl

theorem formB_isAlt : (formB Q R x).IsAlt := by
  intro y
  rw [formB_apply]
  exact Finset.sum_eq_zero fun s _ => by simp only [det3]; ring

/-- the restriction to `Ω` of the product of the list spaces -/
def resMap (X0 : Fin 3 → Finset (ZMod Q)) :
    ((l : Fin 3) → Vspace Q (X0 l)) →ₗ[ℂ] (Fin 3 → Omega Q R → ℂ) where
  toFun g l s := (g l).1 s.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem resMap_injective (X0 : Fin 3 → Finset (ZMod Q)) (hsmall : ∀ l, R + (X0 l).card ≤ Q) :
    Function.Injective (resMap Q R X0) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro g hg
  funext l
  apply Subtype.ext
  apply Vspace_inj_on_Omega Q R (X0 l) (by have := hsmall l; omega) _ (g l).2
  intro s hs
  exact congrFun (congrFun hg l) ⟨s, hs⟩

/-- the space `U` -/
def Uspace (X0 : Fin 3 → Finset (ZMod Q)) : Submodule ℂ (Fin 3 → Omega Q R → ℂ) :=
  LinearMap.range (resMap Q R X0)

theorem finrank_Uspace (X0 : Fin 3 → Finset (ZMod Q)) (hsmall : ∀ l, R + (X0 l).card ≤ Q) :
    finrank ℂ (Uspace Q R X0) = (X0 0).card + (X0 1).card + (X0 2).card := by
  rw [Uspace, LinearMap.finrank_range_of_inj (resMap_injective Q R X0 hsmall),
    Module.finrank_pi_fintype]
  simp [finrank_Vspace, Fin.sum_univ_three]

/-- isotropy of `U` by character sums -/
theorem Uspace_isotropic (X0 : Fin 3 → Finset (ZMod Q))
    (hav : ∀ u ∈ X0 0, ∀ v ∈ X0 1, ∀ w ∈ X0 2, u + v + w ≠ 0)
    (hx : ∀ l, x l ∈ Wspace Q (X0 l) R) :
    ∀ y ∈ Uspace Q R X0, ∀ y' ∈ Uspace Q R X0, formB Q R x y y' = 0 := by
  classical
  rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩
  rw [formB_apply]
  set F : ZMod Q → ℂ := fun s => det3 (fun l => x l s) (fun l => (g l).1 s)
    (fun l => (g' l).1 s)
  have hF : ∑ s : Omega Q R, F s.1 = ∑ s, F s := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun s => s ∈ Omega Q R) F]
    rw [Finset.sum_eq_zero (s := univ) (f := fun s : {s // ¬ s ∈ Omega Q R} => F s.1), add_zero]
    intro s _
    have hs : s.1 ∈ Srun Q R := by simpa [Omega] using s.2
    have h0 : ∀ l, x l s.1 = 0 := fun l => (hx l).2 s.1 hs
    simp [F, det3, h0]
  have e : ∀ s : Omega Q R, det3 (fun l => x l s) (fun l => resMap Q R X0 g l s)
      (fun l => resMap Q R X0 g' l s) = F s.1 := fun s => rfl
  simp_rw [e]
  rw [hF]
  have hxV : ∀ l, x l ∈ Vspace Q (X0 l) := fun l => (hx l).1
  have t := triple_sum_zero Q X0 hav
  have expand : ∀ s, F s =
      x 0 s * (g 1).1 s * (g' 2).1 s - x 0 s * (g' 1).1 s * (g 2).1 s
      - (g 0).1 s * x 1 s * (g' 2).1 s + (g' 0).1 s * x 1 s * (g 2).1 s
      + (g 0).1 s * (g' 1).1 s * x 2 s - (g' 0).1 s * (g 1).1 s * x 2 s := by
    intro s; simp only [F, det3]; ring
  simp_rw [expand]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [t _ _ _ (hxV 0) (g 1).2 (g' 2).2, t _ _ _ (hxV 0) (g' 1).2 (g 2).2,
    t _ _ _ (g 0).2 (hxV 1) (g' 2).2, t _ _ _ (g' 0).2 (hxV 1) (g 2).2,
    t _ _ _ (g 0).2 (g' 1).2 (hxV 2), t _ _ _ (g' 0).2 (g 1).2 (hxV 2)]
  ring

/-- kernel vectors are proportional to the inputs at each position (when `x₀ ≠ 0` there) -/
theorem ker_prop (hx0 : ∀ s ∈ Omega Q R, x 0 s ≠ 0) (y : Fin 3 → Omega Q R → ℂ)
    (hy : y ∈ LinearMap.ker (formB Q R x)) (s : Omega Q R) (l : Fin 3) :
    y l s = y 0 s / x 0 s.1 * x l s.1 := by
  classical
  have hB : ∀ y', formB Q R x y y' = 0 := fun y' => by
    rw [LinearMap.mem_ker] at hy; rw [hy]; rfl
  have hk : ∀ k : Fin 3, det3 (fun l => x l s) (fun l => y l s)
      (fun l => if l = k then 1 else 0) = 0 := by
    intro k
    have := hB (fun l t => if l = k ∧ t = s then 1 else 0)
    rw [formB_apply, Finset.sum_eq_single s] at this
    · simpa using this
    · intro t _ ht
      simp [det3, ht]
    · simp
  have h1 := hk 1
  have h2 := hk 2
  simp [det3] at h1 h2
  have hx := hx0 s.1 s.2
  fin_cases l
  · simp [div_mul_cancel₀ _ hx]
  · simp only [Fin.mk_one, Fin.isValue]
    field_simp
    linear_combination h2
  · simp only [Fin.reduceFinMk, Fin.isValue]
    field_simp
    linear_combination -h1

/-- the injection `U ⊓ ker B → P`, `y ↦ y₀ / x₀` on `Ω` -/
def thetaMap : (Fin 3 → Omega Q R → ℂ) →ₗ[ℂ] (ZMod Q → ℂ) where
  toFun y s := if h : s ∈ Omega Q R then y 0 ⟨s, h⟩ / x 0 s else 0
  map_add' y y' := by
    funext s; by_cases h : s ∈ Omega Q R <;> simp [h, add_div]
  map_smul' c y := by
    funext s; by_cases h : s ∈ Omega Q R <;> simp [h, mul_div_assoc]

theorem card_Omega_le (hRQ : R < Q) : Fintype.card (Omega Q R) ≤ Q - R := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (ZMod Q)))
    (fun s => s ∈ Omega Q R)
  rw [Finset.card_univ, ZMod.card] at h1
  have h2 : R ≤ (univ.filter (fun s : ZMod Q => ¬ s ∈ Omega Q R)).card := by
    have : (range R).image (fun n : ℕ => ((1 + n : ℕ) : ZMod Q)) ⊆
        univ.filter (fun s : ZMod Q => ¬ s ∈ Omega Q R) := by
      intro s hs
      obtain ⟨n, hn, rfl⟩ := mem_image.1 hs
      have hn := mem_range.1 hn
      simp only [mem_filter, mem_univ, true_and, Omega, Srun, Set.mem_compl_iff,
        Set.mem_setOf_eq, not_not, ZMod.val_natCast]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    refine le_trans ?_ (card_le_card this)
    rw [card_image_of_injOn, card_range]
    intro a ha b hb hab
    have ha := mem_range.1 ha; have hb := mem_range.1 hb
    have := congrArg ZMod.val hab
    simp only [ZMod.val_natCast] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  rw [Fintype.card_subtype]
  omega

/-- **B2.6 core**: `Σ |X₀| ≤ dim P + |Ω|` -/
theorem card_le_finrank_multipliers (X0 : Fin 3 → Finset (ZMod Q))
    (hav : ∀ u ∈ X0 0, ∀ v ∈ X0 1, ∀ w ∈ X0 2, u + v + w ≠ 0)
    (hsmall : ∀ l, R + (X0 l).card ≤ Q)
    (hx : ∀ l, x l ∈ Wspace Q (X0 l) R)
    (hx0 : ∀ s ∈ Omega Q R, x 0 s ≠ 0) :
    (X0 0).card + (X0 1).card + (X0 2).card ≤ finrank ℂ (multipliers Q R X0 x) + (Q - R) := by
  rcases Nat.lt_or_ge R Q with hRQ | hRQ
  swap
  · have h0 := hsmall 0; have h1 := hsmall 1; have h2 := hsmall 2
    omega
  set B := formB Q R x
  set U := Uspace Q R X0
  set N : Submodule ℂ (Fin 3 → Omega Q R → ℂ) := U ⊓ LinearMap.ker B
  -- leaf (e)
  have he := isotropic_finrank_bound B (formB_isAlt Q R x) U (Uspace_isotropic Q R x X0 hav hx)
  -- `dim V = 3 |Ω|`
  have hV : finrank ℂ (Fin 3 → Omega Q R → ℂ) = 3 * Fintype.card (Omega Q R) := by
    simp [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card]
  -- `dim ker B ≥ |Ω|`
  let μ : (Omega Q R → ℂ) →ₗ[ℂ] (Fin 3 → Omega Q R → ℂ) :=
    { toFun := fun c l s => c s * x l s.1
      map_add' := fun c c' => by funext l s; simp [add_mul]
      map_smul' := fun a c => by funext l s; simp [mul_assoc] }
  have hμ : Function.Injective μ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    funext s
    have := congrFun (congrFun hc 0) s
    exact (mul_eq_zero.1 this).resolve_right (hx0 s.1 s.2)
  have hμker : LinearMap.range μ ≤ LinearMap.ker B := by
    rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun y' => ?_
    show formB Q R x (μ c) y' = 0
    rw [formB_apply]
    exact Finset.sum_eq_zero fun s _ => by simp only [det3, μ, LinearMap.coe_mk, AddHom.coe_mk]; ring
  have hker : Fintype.card (Omega Q R) ≤ finrank ℂ (LinearMap.ker B) := by
    have := Submodule.finrank_mono hμker
    rwa [LinearMap.finrank_range_of_inj hμ, Module.finrank_fintype_fun_eq_card] at this
  -- `dim N ≤ dim P`
  have hmem : ∀ n : N, thetaMap Q R x n.1 ∈ multipliers Q R X0 x := by
    rintro ⟨n, hnU, hnK⟩
    obtain ⟨g, rfl⟩ := hnU
    refine ⟨fun s hs => ?_, fun l => ⟨(g l).1, (g l).2, fun s hs => ?_⟩⟩
    · have : s ∉ Omega Q R := by simpa [Omega] using hs
      simp [thetaMap, this]
    · simp only [thetaMap, LinearMap.coe_mk, AddHom.coe_mk, hs, dite_true]
      rw [← ker_prop Q R x hx0 _ hnK ⟨s, hs⟩ l]
      rfl
  let φ : N →ₗ[ℂ] multipliers Q R X0 x :=
    LinearMap.codRestrict _ (thetaMap Q R x ∘ₗ N.subtype) hmem
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro n hn
    have hnK : n.1 ∈ LinearMap.ker B := n.2.2
    have hn' : thetaMap Q R x n.1 = 0 := congrArg Subtype.val hn
    apply Subtype.ext
    funext l s
    show n.1 l s = 0
    have h0 : n.1 0 s = 0 := by
      have := congrFun hn' s.1
      simp only [thetaMap, LinearMap.coe_mk, AddHom.coe_mk, s.2, dite_true, Pi.zero_apply] at this
      rcases div_eq_zero_iff.1 this with h | h
      · exact h
      · exact absurd h (hx0 s.1 s.2)
    rw [ker_prop Q R x hx0 n.1 hnK s l, h0]
    simp
  have hNP := LinearMap.finrank_le_finrank_of_injective hφ
  have hU : finrank ℂ U = (X0 0).card + (X0 1).card + (X0 2).card := finrank_Uspace Q R X0 hsmall
  have hk : finrank ℂ ↥(U ⊓ LinearMap.ker B) = finrank ℂ N := rfl
  have hΩ := card_Omega_le Q R hRQ
  have hNU : finrank ℂ N ≤ finrank ℂ U := Submodule.finrank_mono inf_le_left
  rw [hV] at he
  omega

end Circle.OGrid
