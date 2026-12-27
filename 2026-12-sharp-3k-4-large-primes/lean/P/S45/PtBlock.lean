import P.S3.ChartNormal

/-!
# S45/PtBlock — the block computation at `x = y + w` (`prop:w2-tri` (iii), `lem:w2-leaves`, "Nearby points")

At one chart point `(t, v)` with the facts of B3.5 (`PtFacts`: `t ≠ 0`, `ρ ≠ 0`, `ν(K) = ℂ³`,
`τ(p, h, l) = ρ det(νp, νh, νl)` on `D × K × K`, `y ∈ H₀`, `rad ω = K`) and `w ∈ K` with `ν w ≠ 0`:

* `PtFacts.ker_ge`: `H₀ ⊕ ℂw ⊆ ker L_t(y + w)`;
* `PtFacts.mem_ker_iff_block` (**the block computation**): if `A` represents `w` and `I + A` is injective
  modulo `K`, then `ker L_t(y + w) = H₀ ⊕ ℂw` (as a membership statement);
* `PtFacts.eigen_K`: for `g = h₀ + βw` and `k ∈ K`, `τ(g, k, ·) = β τ(y + w, k, ·)` (the distinguished
  eigenform `ℓ(h₀ + βw) = β` on `K / H_x`);
* `PtFacts.block_KT`: `τ(g, k, z) = 0` for `g, k ∈ K`, `z ∈ T` (block diagonal);
* `PtFacts.block_T`: for `z ∈ T`, `τ(y + w, z, q) = t ω((I + A) z, q)`, and `τ(h, z, q) = t ω(A_h z, q)` for `h ∈ K`.

Everything is at a point; no genericity enters except through `PtFacts` and the hypothesis on `I + A`.
-/

open Matrix

noncomputable section

namespace Circle

namespace S45

open S3

variable {m₁ m₂ m₃ : ℕ} (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ)

/-- the facts of B3.5 at one chart point used by the block computation (conclusions (i), (ii), (iv), (v) of
`S3.normalMaps_generic`, and `t ≠ 0`) -/
structure PtFacts : Prop where
  ht : t ≠ 0
  hρ : ρ ≠ 0
  onto : ∀ c : Fin 3 → ℂ, ∃ h ∈ G.Kker T t v, G.nu t v h = c
  det : ∀ p, ∀ h ∈ G.Kker T t v, ∀ l ∈ G.Kker T t v,
    tau3 T t p h l = ρ * FocalChart.det3 (G.nu t v p) (G.nu t v h) (G.nu t v l)
  yH : G.y t v ∈ G.H0 T t v
  rad : ∀ z, (∀ p, G.ωth T t v ρ z p = 0) ↔ z ∈ G.Kker T t v

variable {G T t v ρ}

theorem det3_zero2 (a c : Fin 3 → ℂ) : det3 a 0 c = 0 := by simp [det3]

theorem det3_zero3 (a b : Fin 3 → ℂ) : det3 a b 0 = 0 := by simp [det3]

theorem det3_zero1 (b c : Fin 3 → ℂ) : det3 0 b c = 0 := by simp [det3]

theorem det3_self23 (a b : Fin 3 → ℂ) : det3 a b b = 0 := by simp only [det3]; ring

theorem det3_smul2 (a b c : Fin 3 → ℂ) (s : ℂ) : det3 a (s • b) c = s * det3 a b c := by
  simp only [det3, Pi.smul_apply, smul_eq_mul]; ring

theorem det3_smul3 (a b c : Fin 3 → ℂ) (s : ℂ) : det3 a b (s • c) = s * det3 a b c := by
  simp only [det3, Pi.smul_apply, smul_eq_mul]; ring

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- a vector `u` with `det(u, c, a) = 0` for all `c` is a multiple of `a ≠ 0` -/
theorem exists_smul_of_det3 {u a : Fin 3 → ℂ} (ha : a ≠ 0) (h : ∀ c, det3 u c a = 0) : ∃ β : ℂ, u = β • a := by
  have h0 := h (Pi.single 0 1)
  have h1 := h (Pi.single 1 1)
  have h2 := h (Pi.single 2 1)
  simp [det3] at h0 h1 h2
  have hne : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact ha (by funext i; fin_cases i <;> simp [hc.1, hc.2.1, hc.2.2])
  rcases hne with h' | h' | h'
  · refine ⟨u 0 / a 0, ?_⟩
    funext i; fin_cases i <;> simp <;> field_simp <;> first | linear_combination h0 | linear_combination h1 | linear_combination h2 | linear_combination -h0 | linear_combination -h1 | linear_combination -h2
  · refine ⟨u 1 / a 1, ?_⟩
    funext i; fin_cases i <;> simp <;> field_simp <;> first | linear_combination h0 | linear_combination h1 | linear_combination h2 | linear_combination -h0 | linear_combination -h1 | linear_combination -h2
  · refine ⟨u 2 / a 2, ?_⟩
    funext i; fin_cases i <;> simp <;> field_simp <;> first | linear_combination h0 | linear_combination h1 | linear_combination h2 | linear_combination -h0 | linear_combination -h1 | linear_combination -h2

namespace PtFacts

variable (F : PtFacts G T t v ρ)
include F

theorem yK : G.y t v ∈ G.Kker T t v := F.yH.1

theorem nu_y : G.nu t v (G.y t v) = 0 := F.yH.2

/-- `τ(k₁, k₂, q) = ρ det(νq, νk₁, νk₂)` for `k₁, k₂ ∈ K` -/
theorem tri_KK {k₁ k₂ : Idx m₁ m₂ m₃ → ℂ} (h₁ : k₁ ∈ G.Kker T t v) (h₂ : k₂ ∈ G.Kker T t v)
    (q : Idx m₁ m₂ m₃ → ℂ) :
    tri (T.tauExp t) k₁ k₂ q = ρ * det3 (G.nu t v q) (G.nu t v k₁) (G.nu t v k₂) := by
  rw [(alt3_tauExp T t).cyc q k₁ k₂, ← tau3_eq_tri, F.det q k₁ h₁ k₂ h₂, det3_eq]

/-- `τ(g, k, z) = 0` for `g, k ∈ K`, `z ∈ T`: the contractions by `K` are block diagonal for `D = K + T` -/
theorem block_KT {g k z : Idx m₁ m₂ m₃ → ℂ} (hg : g ∈ G.Kker T t v) (hk : k ∈ G.Kker T t v)
    (hz : z ∈ G.Ttan t v) : tri (T.tauExp t) g k z = 0 := by
  rw [F.tri_KK hg hk, show G.nu t v z = 0 from hz, det3_zero1, mul_zero]

/-- `τ(h₀, k, ·) = 0` for `h₀ ∈ H₀`, `k ∈ K` -/
theorem tri_H0 {h₀ k : Idx m₁ m₂ m₃ → ℂ} (h₀H : h₀ ∈ G.H0 T t v) (hk : k ∈ G.Kker T t v)
    (q : Idx m₁ m₂ m₃ → ℂ) : tri (T.tauExp t) h₀ k q = 0 := by
  rw [F.tri_KK h₀H.1 hk, show G.nu t v h₀ = 0 from h₀H.2, det3_zero2, mul_zero]

/-- the distinguished eigenform at `x = y + w`: `τ(h₀ + βw, k, ·) = β τ(y + w, k, ·)` for `k ∈ K` -/
theorem eigen_K {w h₀ k : Idx m₁ m₂ m₃ → ℂ} (h₀H : h₀ ∈ G.H0 T t v)
    (hk : k ∈ G.Kker T t v) (β : ℂ) (q : Idx m₁ m₂ m₃ → ℂ) :
    tri (T.tauExp t) (h₀ + β • w) k q = β * tri (T.tauExp t) (G.y t v + w) k q := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [F.tri_H0 h₀H hk, F.tri_H0 F.yH hk]; ring

/-- `H₀ ⊕ ℂw ⊆ ker L_t(y + w)` -/
theorem ker_ge {w h₀ : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ G.Kker T t v) (h₀H : h₀ ∈ G.H0 T t v) (β : ℂ) :
    h₀ + β • w ∈ LinearMap.ker (T.Lt t (G.y t v + w)).mulVecLin := by
  rw [mem_ker_iff]
  refine LinearMap.ext fun q => ?_
  have h1 := F.tri_KK F.yK h₀H.1 q
  have h2 := F.tri_KK F.yK hw q
  have h3 := F.tri_KK hw h₀H.1 q
  have h4 := F.tri_KK hw hw q
  rw [show G.nu t v h₀ = 0 from h₀H.2, det3_zero3, mul_zero] at h1 h3
  rw [F.nu_y, det3_zero2, mul_zero] at h2
  rw [det3_self23, mul_zero] at h4
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
    h1, h2, h3, h4]
  ring

/-- on `T`: `τ(y + w, z, q) = t ω((I + A) z, q)` when `A` represents `w ∈ K` -/
theorem block_T {w z : Idx m₁ m₂ m₃ → ℂ} {A : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)}
    (hA : G.Represents T t v ρ w A) (hz : z ∈ G.Ttan t v) (q : Idx m₁ m₂ m₃ → ℂ) :
    tri (T.tauExp t) (G.y t v + w) z q = t * G.ωth T t v ρ (z + A z) q := by
  have hz0 : G.nu t v z = 0 := hz
  have e1 : G.ωth T t v ρ (z + A z) q = G.ωth T t v ρ z q + G.ωth T t v ρ (A z) q := by
    show G.theta T t v ρ _ (z + A z) q = G.theta T t v ρ _ z q + G.theta T t v ρ _ (A z) q
    exact theta_add2 _ _ _ _ _
  rw [e1, hA z q, FocalChart.ωth, theta_eq, theta_eq, hz0, det3_zero2, det3_zero2]
  simp only [map_add, LinearMap.add_apply, mul_zero, sub_zero]
  field_simp [F.ht]

/-- on `T`: `τ(h, z, q) = t ω(A_h z, q)` when `A_h` represents `h` -/
theorem block_T' {h z : Idx m₁ m₂ m₃ → ℂ} {A : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)}
    (hA : G.Represents T t v ρ h A) (hz : z ∈ G.Ttan t v) (q : Idx m₁ m₂ m₃ → ℂ) :
    tri (T.tauExp t) h z q = t * G.ωth T t v ρ (A z) q := by
  have hz0 : G.nu t v z = 0 := hz
  rw [hA z q, theta_eq, hz0, det3_zero2]
  simp only [mul_zero, sub_zero]
  field_simp [F.ht]

/-- **the block computation**: `ker L_t(y + w) = H₀ ⊕ ℂw` for `w ∈ K` with `ν w ≠ 0`, when `A` represents `w`
and `I + A` is injective modulo `K` -/
theorem mem_ker_iff_block {w : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ G.Kker T t v) (hνw : G.nu t v w ≠ 0)
    {A : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)} (hA : G.Represents T t v ρ w A)
    (hinv : ∀ z, z + A z ∈ G.Kker T t v → z ∈ G.Kker T t v) (g : Idx m₁ m₂ m₃ → ℂ) :
    g ∈ LinearMap.ker (T.Lt t (G.y t v + w)).mulVecLin ↔
      ∃ h₀ ∈ G.H0 T t v, ∃ β : ℂ, g = h₀ + β • w := by
  constructor
  · intro hg
    rw [mem_ker_iff] at hg
    have hgq : ∀ q, tri (T.tauExp t) (G.y t v + w) g q = 0 := fun q => by rw [hg]; rfl
    -- `ν g` is a multiple of `ν w`
    have hdet : ∀ c, det3 (G.nu t v g) c (G.nu t v w) = 0 := by
      intro c
      obtain ⟨q, hq, rfl⟩ := F.onto c
      have h1 := F.tri_KK F.yK hq g
      have h2 := F.tri_KK hw hq g
      rw [F.nu_y, det3_zero2, mul_zero] at h1
      have h := hgq q
      rw [map_add, LinearMap.add_apply, LinearMap.add_apply, (alt3_tauExp T t).h23, h1,
        (alt3_tauExp T t).h23 w q g, h2, neg_zero, zero_add, neg_eq_zero] at h
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h F.hρ
      · rw [det3_swap23, h, neg_zero]
    obtain ⟨β, hβ⟩ := exists_smul_of_det3 hνw hdet
    have h0H : (0 : Idx m₁ m₂ m₃ → ℂ) ∈ G.H0 T t v :=
      ⟨by rw [mem_Kker_iff, map_zero], by show G.nu t v 0 = 0; rw [← nuL_apply, map_zero]⟩
    have hww : ∀ q, tri (T.tauExp t) (G.y t v + w) w q = 0 := fun q => by
      have := F.ker_ge hw h0H 1
      rw [mem_ker_iff, zero_add, one_smul] at this
      rw [this]; rfl
    have hg'T : g - β • w ∈ G.Ttan t v := by
      show G.nu t v (g - β • w) = 0
      rw [← nuL_apply, map_sub, map_smul, nuL_apply, nuL_apply, hβ, sub_self]
    have hrad : (g - β • w) + A (g - β • w) ∈ G.Kker T t v := by
      rw [← F.rad]
      intro q
      have h := F.block_T hA hg'T q
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hgq q, hww q, smul_zero, sub_zero] at h
      exact (mul_eq_zero.1 h.symm).resolve_left F.ht
    exact ⟨g - β • w, ⟨hinv _ hrad, hg'T⟩, β, by abel⟩
  · rintro ⟨h₀, h₀H, β, rfl⟩
    exact F.ker_ge hw h₀H β

end PtFacts

end S45

end Circle
