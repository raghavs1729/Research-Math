import P.S3.Graph16Bridge

/-!
# S3/Graph16Chart — the kernel at `x = y + w` and the eigenform `ℓ`

`CentralInput T G` (named hypothesis; source w2-a6.tex l.983–999, Lemmas `w2-normal`–`w2-central` transferred by
`Z`; B3.5(i) `normalMaps`): at chart points, `ν(K_y) = ℂ³`, and `τ(g₀, k, ·) = 0` for `g₀ ∈ H₀`, `k ∈ K_y`.
From it, with `rank L_t(y) = 2k` (chart) and `2r = 2k + 2`:
* `ker_y_add_w`: for `w ∈ K_y` with `ν w ≠ 0` and `rank L_t(y + w) = 2r`, `ker L_t(y + w) = H₀ ⊕ ℂ w`;
* `ellL`: `ℓ(h) = ν_{i₀}(Z_t⁻¹ h)/ν_{i₀}(w)`, with `ℓ(Z_t(h₀ + c w)) = c` (`ell_apply`);
* `deg_ell`: `rank L_t(c y − h₀) ≤ 2k` for `h₀ ∈ H₀` (it kills `K_y`).
-/

open Matrix MvPolynomial Circle

noncomputable section

namespace S3.G16

variable {m₁ m₂ m₃ : ℕ}

theorem tauExp_swap13 (T : Trio m₁ m₂ m₃) (t : ℂ) (u i c : Idx m₁ m₂ m₃) :
    T.tauExp t u i c = -T.tauExp t c i u := by
  rcases u with u | u | u <;> rcases i with i | i | i <;> rcases c with c | c | c <;>
    simp [Trio.tauExp, altExtend]

theorem Lt_swap (T : Trio m₁ m₂ m₃) (t : ℂ) (a b : Idx m₁ m₂ m₃ → ℂ) :
    T.Lt t a *ᵥ b = -(T.Lt t b *ᵥ a) := by
  funext i
  simp only [Trio.Lt, contract, mulVec, dotProduct, Pi.neg_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun u _ => ?_
  rw [tauExp_swap13 T t u i c]; ring

theorem Lt_self (T : Trio m₁ m₂ m₃) (t : ℂ) (a : Idx m₁ m₂ m₃ → ℂ) : T.Lt t a *ᵥ a = 0 := by
  have h := Lt_swap T t a a
  funext i
  have := congrFun h i
  simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢
  linear_combination this / 2

theorem Lt_add (T : Trio m₁ m₂ m₃) (t : ℂ) (a b : Idx m₁ m₂ m₃ → ℂ) : T.Lt t (a + b) = T.Lt t a + T.Lt t b := by
  ext i j; simp [Trio.Lt, contract, add_mul, Finset.sum_add_distrib]

theorem Lt_smul (T : Trio m₁ m₂ m₃) (t c : ℂ) (a : Idx m₁ m₂ m₃ → ℂ) : T.Lt t (c • a) = c • T.Lt t a := by
  ext i j
  simp only [Trio.Lt, contract, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

theorem Lt_sub (T : Trio m₁ m₂ m₃) (t : ℂ) (a b : Idx m₁ m₂ m₃ → ℂ) : T.Lt t (a - b) = T.Lt t a - T.Lt t b := by
  ext i j; simp [Trio.Lt, contract, sub_mul, Finset.sum_sub_distrib]

section chart

variable (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃)

theorem projL_add (i : Fin 3) (z z' : Idx m₁ m₂ m₃ → ℂ) :
    FocalChart.projL i (z + z') = FocalChart.projL i z + FocalChart.projL i z' := by
  funext a; simp only [FocalChart.projL, Pi.add_apply, map_add]; split_ifs <;> ring

theorem projL_smul (i : Fin 3) (c : ℂ) (z : Idx m₁ m₂ m₃ → ℂ) :
    FocalChart.projL i (c • z) = c • FocalChart.projL i z := by
  funext a; simp only [FocalChart.projL, Pi.smul_apply, smul_eq_mul, map_smul]; split_ifs <;> ring

/-- `ν` as a linear map -/
def nuL (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun := G.nu t v
  map_add' z z' := by
    funext i; simp only [FocalChart.nu, Pi.add_apply, map_add, projL_add]; ring
  map_smul' c z := by
    funext i; simp only [FocalChart.nu, Pi.smul_apply, smul_eq_mul, map_smul, projL_smul, RingHom.id_apply]; ring

theorem nuL_apply (t : ℂ) (v z : Idx m₁ m₂ m₃ → ℂ) : nuL G t v z = G.nu t v z := rfl

/-- **chart inputs of Lemma `w2-central`** (named hypothesis) -/
def CentralInput : Prop :=
  ∀ t v, G.Pt t v →
    (∀ c : Fin 3 → ℂ, ∃ h ∈ G.Kker T t v, G.nu t v h = c) ∧
    ∀ g₀ ∈ G.H0 T t v, ∀ k ∈ G.Kker T t v, T.Lt t g₀ *ᵥ k = 0

variable {G T}

set_option maxHeartbeats 1000000 in
/-- **`ker L_t(y + w) = H₀ ⊕ ℂ w` at maximal rank** -/
theorem ker_y_add_w (hCI : CentralInput G T) {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} (hpt : G.Pt t v)
    (hrk : (T.Lt t (G.y t v)).rank = twoK T) (htwo : twoR T = twoK T + 2)
    {w : Idx m₁ m₂ m₃ → ℂ} (hwK : w ∈ G.Kker T t v) (hw : G.nu t v w ≠ 0)
    (hrank : (T.Lt t (G.y t v + w)).rank = twoR T) (h : Idx m₁ m₂ m₃ → ℂ) :
    T.Lt t (G.y t v + w) *ᵥ h = 0 ↔ ∃ h₀ ∈ G.H0 T t v, ∃ c : ℂ, h = h₀ + c • w := by
  classical
  obtain ⟨hsurj, hτ⟩ := hCI t v hpt
  set Kk := LinearMap.ker (T.Lt t (G.y t v)).mulVecLin
  set N := LinearMap.ker (nuL G t v)
  set H0S := Kk ⊓ N
  have hmemH : ∀ x, x ∈ H0S ↔ x ∈ G.H0 T t v := fun x => Iff.rfl
  have hKk : Module.finrank ℂ Kk + twoK T = Fintype.card (Idx m₁ m₂ m₃) := by
    have h1 : Module.finrank ℂ (LinearMap.range (T.Lt t (G.y t v)).mulVecLin) + Module.finrank ℂ Kk =
        Module.finrank ℂ (Idx m₁ m₂ m₃ → ℂ) := LinearMap.finrank_range_add_finrank_ker _
    rw [Matrix.finrank_range_mulVecLin, hrk, Module.finrank_fintype_fun_eq_card] at h1
    omega
  have hH0 : Module.finrank ℂ H0S + 3 = Module.finrank ℂ Kk := by
    set f := (nuL G t v).domRestrict Kk
    have h1 : Module.finrank ℂ (LinearMap.range f) + Module.finrank ℂ (LinearMap.ker f) =
        Module.finrank ℂ Kk := LinearMap.finrank_range_add_finrank_ker f
    have hr : LinearMap.range f = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro c
      obtain ⟨x, hx, hxc⟩ := hsurj c
      exact ⟨⟨x, hx⟩, hxc⟩
    rw [hr, finrank_top, Module.finrank_fin_fun] at h1
    have hk : Module.finrank ℂ (LinearMap.ker f) = Module.finrank ℂ H0S := by
      rw [← Submodule.finrank_map_subtype_eq, LinearMap.ker_domRestrict, Submodule.map_comap_subtype]
    omega
  have hwN : w ∉ H0S := fun hm => hw hm.2
  have hw0 : w ≠ 0 := by rintro rfl; exact hwN (H0S.zero_mem)
  set S := H0S ⊔ Submodule.span ℂ {w}
  have hS : Module.finrank ℂ S = Module.finrank ℂ H0S + 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq H0S (Submodule.span ℂ {w})
    have hinf : H0S ⊓ Submodule.span ℂ {w} = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx.2
      by_cases ha : a = 0
      · simp [ha]
      · exact absurd ((H0S.smul_mem_iff ha).1 hx.1) hwN
    rw [hinf, finrank_bot, finrank_span_singleton hw0] at h1
    omega
  set Kw := LinearMap.ker (T.Lt t (G.y t v + w)).mulVecLin
  have hKw : Module.finrank ℂ Kw + twoR T = Fintype.card (Idx m₁ m₂ m₃) := by
    have h1 : Module.finrank ℂ (LinearMap.range (T.Lt t (G.y t v + w)).mulVecLin) + Module.finrank ℂ Kw =
        Module.finrank ℂ (Idx m₁ m₂ m₃ → ℂ) := LinearMap.finrank_range_add_finrank_ker _
    rw [Matrix.finrank_range_mulVecLin, hrank, Module.finrank_fintype_fun_eq_card] at h1
    omega
  have hSle : S ≤ Kw := by
    refine sup_le (fun x hx => ?_) ?_
    · show T.Lt t (G.y t v + w) *ᵥ x = 0
      have hxK : T.Lt t (G.y t v) *ᵥ x = 0 := hx.1
      rw [Lt_add, add_mulVec, hxK, Lt_swap, hτ x ((hmemH x).1 hx) w hwK, neg_zero, zero_add]
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      show T.Lt t (G.y t v + w) *ᵥ w = 0
      have hwK' : T.Lt t (G.y t v) *ᵥ w = 0 := hwK
      rw [Lt_add, add_mulVec, hwK', Lt_self, zero_add]
  have hEq : S = Kw := Submodule.eq_of_le_of_finrank_eq hSle (by omega)
  constructor
  · intro hh
    have : h ∈ S := hEq ▸ hh
    obtain ⟨h₀, hh₀, wc, hwc, rfl⟩ := Submodule.mem_sup.1 this
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hwc
    exact ⟨h₀, (hmemH h₀).1 hh₀, c, rfl⟩
  · rintro ⟨h₀, hh₀, c, rfl⟩
    have : h₀ + c • w ∈ Kw := hSle (Submodule.add_mem_sup ((hmemH h₀).2 hh₀)
      (Submodule.mem_span_singleton.2 ⟨c, rfl⟩))
    exact this

/-- **`L_t(c y − h₀)` kills `K_y`**, so its rank is at most `2k` -/
theorem deg_ell (hCI : CentralInput G T) {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} (hpt : G.Pt t v)
    (hrk : (T.Lt t (G.y t v)).rank = twoK T) {h₀ : Idx m₁ m₂ m₃ → ℂ} (hh₀ : h₀ ∈ G.H0 T t v) (c : ℂ) :
    (T.Lt t (c • G.y t v - h₀)).rank ≤ twoK T := by
  obtain ⟨-, hτ⟩ := hCI t v hpt
  set Kk := LinearMap.ker (T.Lt t (G.y t v)).mulVecLin
  have hKk : Module.finrank ℂ Kk + twoK T = Fintype.card (Idx m₁ m₂ m₃) := by
    have h1 : Module.finrank ℂ (LinearMap.range (T.Lt t (G.y t v)).mulVecLin) + Module.finrank ℂ Kk =
        Module.finrank ℂ (Idx m₁ m₂ m₃ → ℂ) := LinearMap.finrank_range_add_finrank_ker _
    rw [Matrix.finrank_range_mulVecLin, hrk, Module.finrank_fintype_fun_eq_card] at h1
    omega
  have := rank_le_of_ker (T.Lt t (c • G.y t v - h₀)) Kk (fun k hk => by
    have hk' : T.Lt t (G.y t v) *ᵥ k = 0 := hk
    rw [Lt_sub, Lt_smul, sub_mulVec, Matrix.smul_mulVec, hk', smul_zero, hτ h₀ hh₀ k hk, sub_zero])
  omega

end chart

section ell

variable (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃)

/-- `ℓ(h) = ν_{i₀}(Z_t⁻¹ h) / ν_{i₀}(w)` -/
def ellL (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ) (i₀ : Fin 3) : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ where
  toFun h := G.nu t v (ZtInv T t h) i₀ / G.nu t v w i₀
  map_add' g h := by
    have : ZtInv T t (g + h) = ZtInv T t g + ZtInv T t h := by funext a; simp [ZtInv, mul_add]
    rw [this, ← nuL_apply, map_add, Pi.add_apply, add_div]; rfl
  map_smul' c h := by
    have : ZtInv T t (c • h) = c • ZtInv T t h := by funext a; simp [ZtInv]; ring
    rw [this, ← nuL_apply, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_div_assoc]; rfl

variable {G T}

theorem ell_apply {t : ℂ} {v w : Idx m₁ m₂ m₃ → ℂ} {i₀ : Fin 3} (hw : G.nu t v w i₀ ≠ 0)
    {h₀ : Idx m₁ m₂ m₃ → ℂ} (hh₀ : h₀ ∈ G.H0 T t v) (c : ℂ) :
    ellL G T t v w i₀ (Zt T t (h₀ + c • w)) = c := by
  show G.nu t v (ZtInv T t (Zt T t (h₀ + c • w))) i₀ / G.nu t v w i₀ = c
  have h0 : G.nu t v h₀ = 0 := hh₀.2
  rw [ZtInv_Zt, ← nuL_apply, map_add, map_smul, nuL_apply, nuL_apply, h0, zero_add, Pi.smul_apply, smul_eq_mul,
    mul_div_assoc, div_self hw, mul_one]

set_option maxHeartbeats 1000000 in
/-- **the chart at a point**: kernel of `ω(p)`, maximal rank, and the singular minors at `μ = ℓ(h)` -/
theorem pt_chart (hCI : CentralInput G T) {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} (hpt : G.Pt t v)
    (hrk : (T.Lt t (G.y t v)).rank = twoK T) (htwo : twoR T = twoK T + 2)
    {w : Idx m₁ m₂ m₃ → ℂ} (hwK : w ∈ G.Kker T t v) {i₀ : Fin 3} (hw : G.nu t v w i₀ ≠ 0)
    {p : ZX m₁ m₂ m₃ → ℂ} (hpz : p none = Complex.exp t) (hpx : ∀ a, p (some a) = Zt T t (G.y t v + w) a)
    {J : Finset (Idx m₁ m₂ m₃)} (hJc : J.card = twoR T)
    (hJ : ((omegaPt T p).submatrix (Subtype.val : J → _) Subtype.val).det ≠ 0) :
    (T.Lt t (G.y t v + w)).rank = twoR T ∧
    (∀ h, T.Lt t (G.y t v + w) *ᵥ h = 0 ↔ ∃ h₀ ∈ G.H0 T t v, ∃ c : ℂ, h = h₀ + c • w) ∧
    (∀ h, omegaPt T p *ᵥ h = 0 ↔ ∃ h₀ ∈ G.H0 T t v, ∃ c : ℂ, h = Zt T t (h₀ + c • w)) ∧
    ∀ h, omegaPt T p *ᵥ h = 0 →
      ((contract (T.tauZ (p none)) (fun a => ellL G T t v w i₀ h * p (some a) - h a)).submatrix
        (Subtype.val : J → _) Subtype.val).det = 0 := by
  have hω : omegaPt T p = contract (T.tauZ (Complex.exp t)) (Zt T t (G.y t v + w)) := by
    simp only [omegaPt, hpz]; congr 1; funext a; exact hpx a
  have hnu : G.nu t v w ≠ 0 := fun h0 => hw (by rw [h0]; rfl)
  -- the rank
  have hrank : (T.Lt t (G.y t v + w)).rank = twoR T := by
    apply le_antisymm (S3.rank_Lt_le_twoR T t _)
    rw [rank_Lt_eq, ← hω, ← hJc]
    have h2 := rank_submatrix_le (omegaPt T p) (Subtype.val : J → Idx m₁ m₂ m₃) (Subtype.val : J → Idx m₁ m₂ m₃)
    rw [rank_of_det_ne_zero hJ, Fintype.card_coe] at h2
    exact h2
  have hker := ker_y_add_w hCI hpt hrk htwo hwK hnu hrank
  have hkerω : ∀ h, omegaPt T p *ᵥ h = 0 ↔ ∃ h₀ ∈ G.H0 T t v, ∃ c : ℂ, h = Zt T t (h₀ + c • w) := by
    intro h
    have e := Lt_ker_iff T t (G.y t v + w) (ZtInv T t h)
    rw [Zt_ZtInv, ← hω, hker] at e
    rw [← e]
    constructor
    · rintro ⟨h₀, hh₀, c, hc⟩
      exact ⟨h₀, hh₀, c, by rw [← hc, Zt_ZtInv]⟩
    · rintro ⟨h₀, hh₀, c, rfl⟩
      exact ⟨h₀, hh₀, c, by rw [ZtInv_Zt]⟩
  refine ⟨hrank, hker, hkerω, fun h hh => ?_⟩
  obtain ⟨h₀, hh₀, c, rfl⟩ := (hkerω h).1 hh
  rw [ell_apply hw hh₀]
  have e : (fun a => c * p (some a) - Zt T t (h₀ + c • w) a) = Zt T t (c • G.y t v - h₀) := by
    funext a; rw [hpx]; simp only [Zt, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e, hpz]
  apply det_eq_zero_of_rank_lt
  rw [← rank_Lt_eq, hJc, htwo]
  have := deg_ell hCI hpt hrk hh₀ c
  omega

end ell

/-- **`CentralInput` from B3.5 (i), (ii)** (`normalMaps`): `ν(K) = ℂ³` and `τ(p, h, l) = ρ det(νp, νh, νl)` for
`h, l ∈ K`; then for `g₀ ∈ H₀` (`ν g₀ = 0`) and `k ∈ K`, `τ(·, g₀, k) = 0` -/
theorem centralInput_of_normal {G : FocalChart m₁ m₂ m₃} {T : Trio m₁ m₂ m₃}
    (hNM : ∃ ρ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → ℂ, ∀ t v, G.Pt t v →
      (∀ c : Fin 3 → ℂ, ∃ h ∈ G.Kker T t v, G.nu t v h = c) ∧
      ∀ p, ∀ h ∈ G.Kker T t v, ∀ l ∈ G.Kker T t v,
        tau3 T t p h l = ρ t v * FocalChart.det3 (G.nu t v p) (G.nu t v h) (G.nu t v l)) :
    CentralInput G T := by
  obtain ⟨ρ, hρ⟩ := hNM
  intro t v hpt
  obtain ⟨h1, h2⟩ := hρ t v hpt
  refine ⟨h1, fun g₀ hg₀ k hk => ?_⟩
  funext a
  set e : Idx m₁ m₂ m₃ → ℂ := fun b => if b = a then 1 else 0
  have hτ := h2 e g₀ hg₀.1 k hk
  have hν : G.nu t v g₀ = 0 := hg₀.2
  have hdet : FocalChart.det3 (G.nu t v e) (G.nu t v g₀) (G.nu t v k) = 0 := by
    rw [hν]
    exact Matrix.det_eq_zero_of_row_eq_zero 1 (fun j => by simp)
  rw [hdet, mul_zero] at hτ
  have he : tau3 T t e g₀ k = ∑ j, ∑ l, g₀ j * k l * T.tauExp t a j l := by
    simp only [tau3, e]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have hL : (T.Lt t g₀ *ᵥ k) a = -tau3 T t e g₀ k := by
    rw [he]
    simp only [Trio.Lt, contract, mulVec, dotProduct, Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    have hsw : T.tauExp t j a l = -T.tauExp t a j l := by
      rcases j with j | j | j <;> rcases a with a | a | a <;> rcases l with l | l | l <;>
        simp [Trio.tauExp, altExtend]
    rw [hsw]; ring
  rw [hL, hτ, neg_zero, Pi.zero_apply]

end S3.G16
