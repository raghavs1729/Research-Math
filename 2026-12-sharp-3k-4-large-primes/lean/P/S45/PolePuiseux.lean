import P.S45.RamFrac
import P.S45.PoleAssembly

/-!
# S45/PolePuiseux — B4.9 at the Puiseux extension: both branches for one eigenform

`pole_branch_puiseux`: let `σ` be the twist inertia element (`ι ∘ σ = tw ∘ ι`) and `t` an index with
`σ S_s = S_t` (canonicity of `S`; `t` is the conjugate of `s` under `σ`). Either `σ S_s = S_s` (inertia
fixes `ℓ_s`) or `ℓ_s ≠ ℓ_t` on `H` (inertia moves `ℓ_s`). In both cases, if `m_s` has a pole along `D`
(for the fixed branch; the moved branch needs no pole), then at `w = wH ∘ ι`: every `d_iD` kills the
reduced `G`, and `w(ℓ_s(Y)) ≤ expNeg 1` (`ord ℓ_s(Y) ≥ 1`) for a polynomial field `Y` of `G ∩ H` with
`ℓ_s(Y)` regular. The one nilpotence hypothesis (`J_Yᵀ` nilpotent modulo `𝔪_w` on regular covectors
killing the reduced `G`, B3.15) serves both branches.

* fixed branch: `ι S` has integral exponents (`ι S = ι(σ S) = tw(ι S)`); then so has `ι(ℓ_s(Y))`
  (through `Θ_b`, no commutation of `σ` with `∂` needed), `HT.fixed_expansion` gives the expansion, and
  `inertia_fixed_pole` the two conclusions (an integral positive order is `≥ 1`).
* moved branch: `ramification_ii_puiseux`, `ramification_i_puiseux` with `AF' = AF t`.
-/

open MvPolynomial
open Circle.S45.Hahn

noncomputable section

namespace Circle

namespace S45

attribute [-instance] HahnSeries.powerSeriesAlgebra

variable {m₁ m₂ m₃ : ℕ}

local notation "𝕂" => Kbar m₁ m₂ m₃

namespace HT

theorem intSupp_zero {F : Type*} [Field F] [Algebra ℂ F] : IntSupp (0 : HahnSeries ℚ F) := by
  intro q hq; simp at hq

theorem intSupp_sum {F : Type*} [Field F] [Algebra ℂ F] {α : Type*} (L : Finset α)
    (f : α → HahnSeries ℚ F) (h : ∀ a ∈ L, IntSupp (f a)) : IntSupp (∑ a ∈ L, f a) := by
  classical
  induction L using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact intSupp_zero
  | insert a L ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a L)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem wH_le_expNeg_one {x : HahnSeries ℚ 𝕂} (h : Ge 1 x) : wH 𝕂 x ≤ expNeg 1 := by
  classical
  by_cases h0 : x = 0
  · rw [h0, map_zero]; simp
  rw [wH_def, if_neg h0, expNeg_le_iff]
  unfold Ge at h; rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0] at h; exact_mod_cast h

end HT

variable {T : Trio m₁ m₂ m₃} {ED : EigenData T} {Δ : Finset (Fin ED.n)}
  {D : MvPolynomial (ZX m₁ m₂ m₃) ℂ}
  {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)} {s t : Fin ED.n}

open HT

variable (hDx : PdExt Dx) (hD : Irreducible D)
  (a : Idx m₁ m₂ m₃) (ξ : Kbar m₁ m₂ m₃)
  (hDξ : evxi m₁ m₂ m₃ a ξ D = 0) (hDa : evxi m₁ m₂ m₃ a ξ (pderiv (some a) D) ≠ 0)
  (hξ : ∀ r, ¬ D ∣ r → evxi m₁ m₂ m₃ a ξ r ≠ 0) (ι : Kbar m₁ m₂ m₃ →+* HahnSeries ℚ (Kbar m₁ m₂ m₃))
  (hιp : ∀ r, ι (pb r) = JD m₁ m₂ m₃ a ξ r)
  (hint : ∀ b (y : Kbar m₁ m₂ m₃), ThB Dx D a ξ b (ι y) = ι (thD D Dx b y))

include hDx hD hDξ hDa hξ hιp hint in
/-- **B4.9 at the Puiseux extension, one eigenform, both branches** -/
theorem pole_branch_puiseux (hst : GStable ED Δ)
    (σ : 𝕂 ≃ₐ[Kzx m₁ m₂ m₃] 𝕂) (hσ : ∀ y, ι (σ y) = tw (ι y))
    (AF : ActiveForm ED Δ Dx s) (AF' : ActiveForm ED Δ Dx t)
    (hS : Sval 𝕂 T AF.ρ AF.nv ≠ 0) (hS' : Sval 𝕂 T AF'.ρ AF'.nv ≠ 0)
    (hi : ∀ i a, listOf a = i →
      alphaLog 𝕂 T AF.nv i a * Sval 𝕂 T AF.ρ AF.nv = Dx a (Sval 𝕂 T AF.ρ AF.nv))
    (hi' : ∀ i a, listOf a = i →
      alphaLog 𝕂 T AF'.nv i a * Sval 𝕂 T AF'.ρ AF'.nv = Dx a (Sval 𝕂 T AF'.ρ AF'.nv))
    (hii : ∀ i w, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx w (alphaLog 𝕂 T AF.nv i a) * g a +
        (∑ a, alphaLog 𝕂 T AF.nv i a * w a) * (∑ a, alphaLog 𝕂 T AF.nv i a * g a) = 0)
    (hii' : ∀ i w, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx w (alphaLog 𝕂 T AF'.nv i a) * g a +
        (∑ a, alphaLog 𝕂 T AF'.nv i a * w a) * (∑ a, alphaLog 𝕂 T AF'.nv i a * g a) = 0)
    (hiii : ∀ i, ∀ g ∈ kerF 𝕂 T, ∑ a, alphaLog 𝕂 T AF.nv i a * g a = ED.lam s g)
    (hiii' : ∀ i, ∀ g ∈ kerF 𝕂 T, ∑ a, alphaLog 𝕂 T AF'.nv i a * g a = ED.lam t g)
    (hσS : σ (Sval 𝕂 T AF.ρ AF.nv) = Sval 𝕂 T AF'.ρ AF'.nv)
    (hdich : σ (Sval 𝕂 T AF.ρ AF.nv) = Sval 𝕂 T AF.ρ AF.nv ∨
      ∃ g ∈ kerF 𝕂 T, ED.lam s g ≠ ED.lam t g)
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hYG : (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ Gsp ED Δ)
    (hYH : (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ kerF 𝕂 T)
    (hγ : wH 𝕂 (ι (ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)))) ≤ 1)
    (hnil : ∀ c : Idx m₁ m₂ m₃ → 𝕂, (∀ a, wH 𝕂 (ι (c a)) ≤ 1) →
      (∀ g ∈ Gsp ED Δ, (∀ a, wH 𝕂 (ι (g a)) ≤ 1) → wH 𝕂 (ι (∑ a, c a * g a)) < 1) →
      ∃ N : ℕ, ∀ b, wH 𝕂 (ι (((Matrix.of fun b a =>
          Dx b ((toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) a)) ^ N).mulVec c b)) < 1)
    (u w' : Idx m₁ m₂ m₃) (huw : listOf u ≠ listOf w')
    (hpole : 1 < wH 𝕂 (ι (Dx u (Dx w' (Sval 𝕂 T AF.ρ AF.nv) / Sval 𝕂 T AF.ρ AF.nv)))) :
    (∀ i, ∀ g ∈ Gsp ED Δ, (∀ a, wH 𝕂 (ι (g a)) ≤ 1) → wH 𝕂 (ι (dListApply D i g)) < 1) ∧
    wH 𝕂 (ι (ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)))) ≤ expNeg 1 := by
  set S := Sval 𝕂 T AF.ρ AF.nv
  set w := (wH 𝕂).comap ι
  have hwv : ∀ y, w y = wH 𝕂 (ι y) := fun y => rfl
  have hw : IsPadicExt D w := isPadicExt_w hD a ξ hDξ hDa hξ ι hιp
  set Yb : Idx m₁ m₂ m₃ → 𝕂 := toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)
  have hYb : ∀ a, Yb a = pb (Y a) := fun a => rfl
  have hY' : ∀ a c, w (Dx c (Yb a)) ≤ 1 := fun a c => by
    rw [hYb, Dx_pb hDx]; exact v_polyBar_le_one hD hw _
  rcases hdich with hfix | ⟨g₀, hg₀, hne₀⟩
  · -- inertia fixes `ℓ_s`: integral exponents
    have hSi : IntSupp (ι S) := by
      rw [intSupp_iff_tw, ← hσ, hfix]
    obtain ⟨q, r, hr, hr', hexp⟩ := fixed_expansion hDx hD a ξ hDξ hDa hξ ι hιp hint hS hSi
    have hlogS : ∀ i b, listOf b = i → alphaLog 𝕂 T AF.nv i b = Dx b S / S := fun i b h => by
      rw [eq_div_iff hS]; exact hi i b h
    obtain ⟨hkill, hY⟩ := inertia_fixed_pole hDx hD hw AF hS hi hii hiii q r hr hr'
      (fun i b hb => by rw [hlogS i b hb]; exact hexp b) u w' huw hpole
    -- `ι(ℓ_s(Y))` has integral exponents
    have hφ : ∀ b, IntSupp (phiB Dx D a ξ b) := fun b => by
      unfold phiB; exact ((intSupp_JD a ξ D).mul intSupp_single_one.inv).mul (intSupp_C _)
    have hαi : ∀ b, IntSupp (ι (alphaLog 𝕂 T AF.nv 0 b)) := fun b => by
      by_cases hb : listOf b = 0
      · rw [hlogS 0 b hb]
        have e : ι (Dx b S / S) = ThB Dx D a ξ b (ι S) * (ι S)⁻¹ * (JD m₁ m₂ m₃ a ξ D)⁻¹ := by
          rw [← iota_Dmul a ξ ι hint, ← hιp, ← map_inv₀, ← map_inv₀, ← map_mul, ← map_mul]
          congr 1
          have hD0 : pb D ≠ 0 := (map_ne_zero_iff _ pb_injective).2 hD.ne_zero
          field_simp
        rw [e, ThB_apply]
        exact ((((intSupp_JD a ξ D).mul (hSi.dmap _)).add ((hφ b).mul hSi.thetaT)).mul hSi.inv).mul
          (intSupp_JD a ξ D).inv
      · rw [alphaLog_off AF hb, map_zero]; exact intSupp_zero
    have hγi : IntSupp (ι (ED.lam s Yb)) := by
      rw [← hiii 0 Yb hYH, map_sum]
      exact intSupp_sum _ _ fun b _ => by
        rw [map_mul, hYb, hιp]; exact (hαi b).mul (intSupp_JD a ξ _)
    have hγp : Pos (ι (ED.lam s Yb)) := (wH_le_one_iff _).1 hγ
    obtain ⟨hlt, himp⟩ := hY Yb hYG hYH hY' hγ
      (fun c => (wH_le_one_iff _).2 (der_intSupp hDx hD a ξ hDξ hDa hξ ι hιp hint c hγi hγp).2) hnil
    refine ⟨hkill, ?_⟩
    have h1 := (himp fun h => by
      rw [hwv] at h ⊢
      refine wH_le_expNeg_one (intSupp_ge_one hγi ?_)
      by_cases h0 : ι (ED.lam s Yb) = 0
      · rw [h0]; unfold Above; rw [HahnSeries.orderTop_zero]; exact WithTop.coe_lt_top _
      unfold Above
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0]
      rw [wH_def, if_neg h0, ← expNeg_zero, expNeg, expNeg, WithZero.coe_lt_coe,
        Multiplicative.ofAdd_lt, neg_lt_neg_iff] at h
      exact_mod_cast h).2
    rw [v_polyBar_D hD hw] at h1
    exact h1
  · -- inertia moves `ℓ_s`
    have htw : ι (Sval 𝕂 T AF'.ρ AF'.nv) = tw (ι S) := by rw [← hσS, hσ]
    have hne : ∃ b, Dx b S / S ≠ Dx b (Sval 𝕂 T AF'.ρ AF'.nv) / Sval 𝕂 T AF'.ρ AF'.nv := by
      by_contra hall
      push_neg at hall
      apply hne₀
      rw [← hiii 0 g₀ hg₀, ← hiii' 0 g₀ hg₀]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : listOf b = 0
      · rw [eq_div_iff hS |>.2 (hi 0 b hb), eq_div_iff hS' |>.2 (hi' 0 b hb), hall b]
      · rw [alphaLog_off AF hb, alphaLog_off AF' hb]
    have hkill := ramification_ii_puiseux hDx hD a ξ hDξ hDa hξ ι hιp hint hst AF AF' hS hS' hi hi'
      hii hii' htw hne hw
    refine ⟨fun i g hg hgr => lt_of_le_of_lt (hkill i g hg hgr) expNeg_one_lt_one, ?_⟩
    refine ramification_i_puiseux hDx hD a ξ hDξ hDa hξ ι hιp hint hst AF AF' hS hS' hi hi' hii hii'
      hiii hiii' htw hne Y hYG hYH hγ fun x hx => hnil _ (fun c => ?_) fun g hg hgr => ?_
    · rw [map_sum]
      refine Valuation.map_sum_le _ fun i _ => ?_
      rw [map_mul, map_mul]
      refine mul_le_one' (hx i) ?_
      split_ifs
      · exact v_polyBar_le_one hD hw _
      · simp
    · have e : ∑ c, (∑ i, x i * if listOf c = i then polyBar (pderiv (some c) D) else 0) * g c =
          ∑ i, x i * dListApply D i g := by
        simp only [dListApply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ => ?_
        split_ifs <;> ring
      show w _ < 1
      rw [e]
      refine Valuation.map_sum_lt' _ zero_lt_one fun i _ => ?_
      rw [mul_comm]
      exact IF.mul_lt_one_of_lt_le w (lt_of_le_of_lt (hkill i g hg hgr) expNeg_one_lt_one) (hx i)

section Assembly

/-- `M = ∏_{s ∈ Δ} ∂_u ∂_w log S_s` (with `AF : ∀ s : Δ`, the finding 5) -/
def mixedMΔ (AF : ∀ s : Δ, ActiveForm ED Δ Dx s) (u w : Idx m₁ m₂ m₃) : 𝕂 :=
  ∏ s : Δ, Dx u (Dx w (Sval 𝕂 T (AF s).ρ (AF s).nv) / Sval 𝕂 T (AF s).ρ (AF s).nv)

/-- **canonicity of `S`** (with `Δ` closed under conjugation and `ℓ` injective on indices): every
automorphism `σ` of `K̄/ℂ(z,x)` carries `S_s` to `S_{τ s}` for a map `τ : Δ → Δ`, and either fixes `S_s`
or moves `ℓ_s` on `H` (`ℓ_s ≠ ℓ_{τ s}` there). On the Galois side: `τ s` is the conjugate of `s`
(`exists_conj_mem`), `σ S_s = S_{τ s}` is the hypothesis `hcan` of `mixed_mem_kzx`, and the
dichotomy is `τ s = s` (then `S_{τ s} = S_s`) or `τ s ≠ s` (then `ℓ_s ≠ ℓ_{τ s}`). -/
def Canonical (AF : ∀ s : Δ, ActiveForm ED Δ Dx s) : Prop :=
  ∀ σ : 𝕂 ≃ₐ[Kzx m₁ m₂ m₃] 𝕂, ∃ τ : Δ → Δ, ∀ s : Δ,
    σ (Sval 𝕂 T (AF s).ρ (AF s).nv) = Sval 𝕂 T (AF (τ s)).ρ (AF (τ s)).nv ∧
    (σ (Sval 𝕂 T (AF s).ρ (AF s).nv) = Sval 𝕂 T (AF s).ρ (AF s).nv ∨
      ∃ g ∈ kerF 𝕂 T, ED.lam s g ≠ ED.lam (τ s) g)

include hDx in
/-- **B4.9 (`poleOrder`) in form for every extension `v`**, from the logarithmic
equations, canonicity, `GStable`, rationality of `M` and of `M·N(Y)²` (`mixed_mem_kzx`,
`norm_mem_kzx`), regularity of the `ℓ_s(Y)` and nilpotence of `J_Yᵀ` modulo the maximal ideal on regular
covectors killing the reduced `G` -/
theorem poleOrder_puiseux (hst : GStable ED Δ) (AF : ∀ s : Δ, ActiveForm ED Δ Dx s)
    (hcan : Canonical AF)
    (hS : ∀ s : Δ, Sval 𝕂 T (AF s).ρ (AF s).nv ≠ 0)
    (hi : ∀ s : Δ, ∀ i a, listOf a = i →
      alphaLog 𝕂 T (AF s).nv i a * Sval 𝕂 T (AF s).ρ (AF s).nv = Dx a (Sval 𝕂 T (AF s).ρ (AF s).nv))
    (hii : ∀ s : Δ, ∀ i w, ∀ g ∈ Gsp ED Δ,
      ∑ a, dDir Dx w (alphaLog 𝕂 T (AF s).nv i a) * g a +
        (∑ a, alphaLog 𝕂 T (AF s).nv i a * w a) * (∑ a, alphaLog 𝕂 T (AF s).nv i a * g a) = 0)
    (hiii : ∀ s : Δ, ∀ i, ∀ g ∈ kerF 𝕂 T, ∑ a, alphaLog 𝕂 T (AF s).nv i a * g a = ED.lam s g)
    (u w' : Idx m₁ m₂ m₃) (huw : listOf u ≠ listOf w')
    (hMrat : ∃ c : Kzx m₁ m₂ m₃, algebraMap (Kzx m₁ m₂ m₃) 𝕂 c = mixedMΔ AF u w')
    (hD : Irreducible D) (hDx' : ∃ a, some a ∈ D.vars)
    {v : Valuation 𝕂 Γq} (hv : IsPadicExt D v) (hpole : 1 < v (mixedMΔ AF u w'))
    (Y : Idx m₁ m₂ m₃ → MvPolynomial (ZX m₁ m₂ m₃) ℂ)
    (hYG : (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ Gsp ED Δ)
    (hYH : (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) ∈ kerF 𝕂 T)
    (hMN : ∃ c : Kzx m₁ m₂ m₃, algebraMap (Kzx m₁ m₂ m₃) 𝕂 c = mixedMΔ AF u w' *
      (∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) ^ 2)
    (hreg : ∀ s : Δ, ∀ v' : Valuation 𝕂 Γq, IsPadicExt D v' →
      v' (ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) ≤ 1)
    (hnil : ∀ v' : Valuation 𝕂 Γq, IsPadicExt D v' →
      ∀ c : Idx m₁ m₂ m₃ → 𝕂, (∀ a, v' (c a) ≤ 1) →
      (∀ g ∈ Gsp ED Δ, (∀ a, v' (g a) ≤ 1) → v' (∑ a, c a * g a) < 1) →
      ∃ N : ℕ, ∀ b, v' (((Matrix.of fun b a =>
          Dx b ((toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a)) a)) ^ N).mulVec c b) < 1) :
    v (mixedMΔ AF u w' *
        (∏ s ∈ Δ, ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) ^ 2) ≤ 1 ∧
    (∀ i, ∀ g ∈ Gsp ED Δ, (∀ a, v (g a) ≤ 1) → v (dListApply D i g) ≤ expNeg 1) := by
  obtain ⟨a, ha⟩ := hDx'
  obtain ⟨ξ, hDξ, hDa, hξ⟩ := exists_simple_point hD ha
  obtain ⟨ι, ⟨j₀, hj₀⟩, hιp, hint⟩ := exists_iota_D hDx hD a ξ hDξ hDa hξ
  obtain ⟨σ, hσ⟩ := exists_conj_of_fix (K := Kzx m₁ m₂ m₃) ι tw fun c => by
    rw [hj₀]; exact (intSupp_iff_tw _).1 (intSupp_phi _)
  obtain ⟨τ, hτ⟩ := hcan σ
  set w := (wH 𝕂).comap ι
  have hw : IsPadicExt D w := isPadicExt_w hD a ξ hDξ hDa hξ ι hιp
  have hbranch : ∀ s : Δ,
      1 < w (Dx u (Dx w' (Sval 𝕂 T (AF s).ρ (AF s).nv) / Sval 𝕂 T (AF s).ρ (AF s).nv)) →
      (∀ i, ∀ g ∈ Gsp ED Δ, (∀ a, w (g a) ≤ 1) → w (dListApply D i g) < 1) ∧
      w (ED.lam s (toBar fun a => algebraMap _ (Kzx m₁ m₂ m₃) (Y a))) ≤ expNeg 1 := fun s hp =>
    pole_branch_puiseux hDx hD a ξ hDξ hDa hξ ι hιp hint hst σ hσ (AF s) (AF (τ s)) (hS s)
      (hS (τ s)) (hi s) (hi (τ s)) (hii s) (hii (τ s)) (hiii s) (hiii (τ s)) (hτ s).1 (hτ s).2 Y hYG
      hYH (hreg s w hw) (hnil w hw) u w' huw hp
  -- a pole of some `m_s` at `w`
  have hwM : 1 < w (mixedMΔ AF u w') := by
    obtain ⟨c, hc⟩ := hMrat
    rw [← hc] at hpole ⊢; rwa [padicExt_agree' hD hv hw c] at hpole
  have hex : ∃ s : Δ,
      1 < w (Dx u (Dx w' (Sval 𝕂 T (AF s).ρ (AF s).nv) / Sval 𝕂 T (AF s).ρ (AF s).nv)) := by
    by_contra hall
    push_neg at hall
    apply not_le.2 hwM
    rw [mixedMΔ, map_prod]
    exact Finset.prod_le_one' fun s _ => hall s
  obtain ⟨s₀, hs₀⟩ := hex
  refine ⟨?_, fun i => kills_transfer' hst hD hw hv i ((hbranch s₀ hs₀).1 i)⟩
  have hwi := poleOrder_i_of hDx hD ⟨a, ha⟩ hw AF u w' hS _ (fun s => hreg s w hw)
    fun s hp => (hbranch s hp).2
  obtain ⟨c, hc⟩ := hMN
  change w (mixedMΔ AF u w' * _) ≤ 1 at hwi
  rw [← hc] at hwi ⊢
  rwa [padicExt_agree' hD hv hw c]

end Assembly

end S45

end Circle
