import P.S45.BranchLibQBase
import P.S45.BranchLibQChartNormal

/-!
# The pencil `x = y + s w` with vanishing residue: limits of second forms (B3.6 (a))

w2-a6.tex, proof of Lemma `w2-central`(a). Abstract setting of `Pencil.lean`: normal data `u` at `y`, `w = Σ a₀ₗ uₗ`,
`a₀ ≠ 0`, `B_s = τ(y) + s τ(w)`, the block `b` of `exists_split`. For `h ∈ H₀ ⊕ ℂ w` (`InPencil`) put
`σ_s(p, h) = resW(B_s)(τ(p, h)) − (κ(h)/s) ν(p)` with `κ(h)` the coefficient of `w`. Then, for small `s ≠ 0`:

* `B_s(σ_s(p, h)) = τ(p, h)` and `B_s h = 0` (responses and kernel vectors at `x = y + s w`);
* `B_s(σ_s(p, h), σ_s(q, h')) = W_s(τ(p,h), τ(q,h')) + κ(h) κ(h') s⁻¹ τ(w, νp, νq)` (`gram_pencil`);
* `W_s → τ(y)(r, r')` as `s → 0` for any `T`-responses `r, r'` (`tendsto_W`).

So when `τ(w, νp, νq) = 0` the second forms at `x` converge to `τ(y)(r, r')`.
-/

open Matrix Module Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem resW_add {n : ℕ} (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (b : Fin n → V) (f f' : V →ₗ[ℂ] ℂ) :
    resW B b (f + f') = resW B b f + resW B b f' := by
  simp only [resW, cW, ← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [LinearMap.add_apply]
  rw [show (fun j => f (b j) + f' (b j)) = (fun j => f (b j)) + (fun j => f' (b j)) from rfl, add_vecMul]
  rfl

theorem resW_smul {n : ℕ} (B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (b : Fin n → V) (c : ℂ) (f : V →ₗ[ℂ] ℂ) :
    resW B b (c • f) = c • resW B b f := by
  simp only [resW, cW, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [show (fun j => c * f (b j)) = c • (fun j => f (b j)) from rfl, smul_vecMul]
  rfl

theorem resW_pair' {n : ℕ} {B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ} {b : Fin n → V} (hdet : (gramB B b).det ≠ 0)
    (f f' : V →ₗ[ℂ] ℂ) : B (resW B b f) (resW B b f') = ∑ j, cW B b f' j * f (b j) := resW_pair hdet f f'

end S3Q
namespace S3.NormalData
open S3Q

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

variable {τ : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ} {y : V} {u : Fin 3 → V} (D : NormalData τ y u)

/-- `T`-responses: `τ(y, r, c) = f(c)` on the kernel of the normal map -/
def TResp_Q (_ : NormalData τ y u) (f : V →ₗ[ℂ] ℂ) (r : V) : Prop := ∀ c, nrm τ u c = 0 → τ y r c = f c

include D

/-- two `T`-responses give the same pairing as the block responses at `y` -/
theorem pair_tresp_Q {n : ℕ} {b : Fin n → V} (hbN : ∀ i, nrm τ u (b i) = 0)
    (hb0 : (Matrix.of fun i j => τ y (b i) (b j)).det ≠ 0)
    (hdec : ∀ v, ∃ (c : Fin n → ℂ) (h : V) (a : Fin 3 → ℂ), τ y h = 0 ∧ nrm τ u h = 0 ∧
      v = ∑ i, c i • b i + h + uComb u a)
    {f f' : V →ₗ[ℂ] ℂ} (hf : ∀ h, τ y h = 0 → nrm τ u h = 0 → f h = 0)
    (hf' : ∀ h, τ y h = 0 → nrm τ u h = 0 → f' h = 0) {r r' : V} (hr : D.TResp_Q f r) (hr' : D.TResp_Q f' r') :
    τ y (resW (τ y) b f) (resW (τ y) b f') = τ y r r' := by
  have hA := D.alt
  have hb0' : (gramB (τ y) b).det ≠ 0 := hb0
  have hyK : ∀ v k', τ y k' = 0 → τ y v k' = 0 := fun v k' hk' => by rw [hA.h23, hk']; simp
  have key : ∀ {g : V →ₗ[ℂ] ℂ} {s : V}, (∀ h, τ y h = 0 → nrm τ u h = 0 → g h = 0) → D.TResp_Q g s →
      τ y (resW (τ y) b g) = τ y s := by
    intro g s hg hs
    refine D.ext_split hdec (fun i => ?_) (fun h hh hN => ?_) (fun a => ?_)
    · rw [resW_spec hb0', hs _ (hbN i)]
    · rw [hyK _ _ hh, hyK _ _ hh]
    · rw [hyK _ _ (D.ker_uComb a), hyK _ _ (D.ker_uComb a)]
  have h1 : τ y (resW (τ y) b f - r) = 0 := by rw [map_sub, key hf hr, sub_self]
  have h2 : τ y (resW (τ y) b f' - r') = 0 := by rw [map_sub, key hf' hr', sub_self]
  have e1 : resW (τ y) b f = r + (resW (τ y) b f - r) := by abel
  have e2 : resW (τ y) b f' = r' + (resW (τ y) b f' - r') := by abel
  rw [e1, e2]
  simp only [map_add, LinearMap.add_apply, h1, LinearMap.zero_apply, add_zero, hyK _ _ h2]

end S3.NormalData
namespace S3Q
open S3

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-! ### the pencil -/

/-- the data of the pencil -/
structure PencilData (τ : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (y : V) (u : Fin 3 → V) where
  D : NormalData τ y u
  a₀ : Fin 3 → ℂ
  l₀ : Fin 3
  ha : a₀ l₀ ≠ 0
  n : ℕ
  b : Fin n → V
  hbN : ∀ i, nrm τ u (b i) = 0
  hb0 : (Matrix.of fun i j => τ y (b i) (b j)).det ≠ 0
  hdec : ∀ v, ∃ (c : Fin n → ℂ) (h : V) (a : Fin 3 → ℂ), τ y h = 0 ∧ nrm τ u h = 0 ∧
    v = ∑ i, c i • b i + h + uComb u a

namespace PencilData

variable {τ : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ} {y : V} {u : Fin 3 → V}

/-- pencil data from normal data and `a₀ ≠ 0` -/
theorem exists_of (D : NormalData τ y u) {a₀ : Fin 3 → ℂ} (ha : a₀ ≠ 0) :
    ∃ P : PencilData τ y u, P.a₀ = a₀ := by
  obtain ⟨l₀, hl₀⟩ := Function.ne_iff.1 ha
  obtain ⟨n, b, hbN, hb0, hdec⟩ := D.exists_split
  exact ⟨⟨D, a₀, l₀, hl₀, n, b, hbN, hb0, hdec⟩, rfl⟩

variable (P : PencilData τ y u)
include P

def w : V := uComb u P.a₀
def B (s : ℂ) : V →ₗ[ℂ] V →ₗ[ℂ] ℂ := τ y + s • τ P.w
def η (_ : PencilData τ y u) : ℂ := τ (u 0) (u 1) (u 2)
/-- the coefficient of `w` -/
def κ (h : V) : ℂ := nrm τ u h P.l₀ / (P.η * P.a₀ P.l₀)
/-- `h ∈ H₀ ⊕ ℂ w` -/
def InPencil (h : V) : Prop := τ y h = 0 ∧ nrm τ u h = (P.κ h * P.η) • P.a₀
/-- responses at `x = y + s w` -/
def σ (s : ℂ) (p h : V) : V := resW (P.B s) P.b (τ p h) - (s⁻¹ * P.κ h) • P.D.nu p
/-- the regular part of the Gram matrix -/
def W (s : ℂ) (f f' : V →ₗ[ℂ] ℂ) : ℂ := ∑ j, cW (P.B s) P.b f' j * f (P.b j)

theorem hw : τ y P.w = 0 := P.D.ker_uComb P.a₀
theorem nrm_w : nrm τ u P.w = P.η • P.a₀ := P.D.alt.nrm_uComb_Q u P.a₀
theorem η_ne : P.η ≠ 0 := P.D.vol

theorem κ_w : P.κ P.w = 1 := by
  rw [κ, nrm_w, Pi.smul_apply, smul_eq_mul, div_self (mul_ne_zero P.η_ne P.ha)]

theorem κ_add (h h' : V) : P.κ (h + h') = P.κ h + P.κ h' := by
  simp only [κ, map_add, Pi.add_apply, add_div]

theorem κ_smul (c : ℂ) (h : V) : P.κ (c • h) = c * P.κ h := by
  simp only [κ, map_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc]

theorem InPencil.sub {h : V} (hh : P.InPencil h) : τ y (h - P.κ h • P.w) = 0 ∧
    nrm τ u (h - P.κ h • P.w) = 0 := by
  refine ⟨by rw [map_sub, hh.1, map_smul, P.hw, smul_zero, sub_zero], ?_⟩
  rw [map_sub, hh.2, map_smul, P.nrm_w, smul_smul, sub_self]

theorem inPencil_w : P.InPencil P.w := ⟨P.hw, by rw [P.κ_w, one_mul, P.nrm_w]⟩

theorem B_apply (s : ℂ) (v v' : V) : P.B s v v' = τ y v v' + s * τ P.w v v' := by simp [B]

theorem B_zero : P.B 0 = τ y := by simp [B]

theorem bK (i : Fin P.n) (k : V) (hk : τ y k = 0) : τ P.w (P.b i) k = 0 := by
  rw [P.D.alt.h12, P.D.tan _ (P.hbN i) P.w k P.hw hk, neg_zero]

theorem yK (v k : V) (hk : τ y k = 0) : τ y v k = 0 := by rw [P.D.alt.h23, hk]; simp

/-- the block response is orthogonal to `K` -/
theorem rK (s : ℂ) (f : V →ₗ[ℂ] ℂ) (k : V) (hk : τ y k = 0) : P.B s (resW (P.B s) P.b f) k = 0 := by
  rw [B_apply, P.yK _ _ hk, zero_add, resW, map_sum, LinearMap.sum_apply, Finset.sum_eq_zero, mul_zero]
  intro i _
  rw [map_smul, LinearMap.smul_apply, P.bK i k hk, smul_zero]

theorem Ur (s : ℂ) (f : V →ₗ[ℂ] ℂ) (k : V) (hk : τ y k = 0) : P.B s k (resW (P.B s) P.b f) = 0 := by
  have h1 := P.rK s f k hk
  rw [B_apply, P.yK _ _ hk, zero_add] at h1
  rw [B_apply, hk, LinearMap.zero_apply, zero_add, P.D.alt.h23, mul_neg, h1, neg_zero]

theorem gram_ne (s : ℂ) (hs : (gramB (P.B s) P.b).det ≠ 0) : (gramB (P.B s) P.b).det ≠ 0 := hs

/-- responses for `H₀` -/
theorem resp_H (s : ℂ) (hs : (gramB (P.B s) P.b).det ≠ 0) (p k : V) (hk : τ y k = 0) (hkN : nrm τ u k = 0) :
    P.B s (resW (P.B s) P.b (τ p k)) = τ p k := by
  have hA := P.D.alt
  have hkill : ∀ k', τ y k' = 0 → τ p k k' = 0 := fun k' hk' => by
    rw [← hA.cyc, P.D.kill hk hkN hk']
  refine P.D.ext_split P.hdec (fun i => resW_spec hs _ i) (fun h hh _ => ?_) (fun a => ?_)
  · rw [P.rK s _ _ hh, hkill _ hh]
  · rw [P.rK s _ _ (P.D.ker_uComb a), hkill _ (P.D.ker_uComb a)]

/-- the response for `w` -/
theorem resp_w (s : ℂ) (hs0 : s ≠ 0) (hs : (gramB (P.B s) P.b).det ≠ 0) (p : V) :
    P.B s (resW (P.B s) P.b (τ p P.w) - s⁻¹ • P.D.nu p) = τ p P.w := by
  have hA := P.D.alt
  have hν : ∀ k', τ (P.D.nu p) P.w k' = -τ P.w (P.D.nu p) k' := fun k' => hA.h12 _ _ _
  have hpν : ∀ k', τ y k' = 0 → τ p P.w k' = -τ P.w (P.D.nu p) k' := fun k' hk' => by
    have := P.D.tan _ (P.D.nrm_sub_nu p) P.w k' P.hw hk'
    rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, sub_eq_zero, hν] at this
    exact this
  have hsν : ∀ v, P.B s (s⁻¹ • P.D.nu p) v = τ P.w (P.D.nu p) v := fun v => by
    rw [map_smul, LinearMap.smul_apply, B_apply, P.D.ker_nu, LinearMap.zero_apply, zero_add, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  refine P.D.ext_split P.hdec (fun i => ?_) (fun h hh hN => ?_) (fun a => ?_)
  · rw [map_sub, LinearMap.sub_apply, resW_spec hs, hsν, hA.h23 P.w (P.b i), P.bK i _ (P.D.ker_nu p), neg_zero,
      sub_zero]
  · rw [map_sub, LinearMap.sub_apply, P.rK s _ _ hh, hsν, hpν h hh, zero_sub]
  · rw [map_sub, LinearMap.sub_apply, P.rK s _ _ (P.D.ker_uComb a), hsν, hpν _ (P.D.ker_uComb a), zero_sub]

/-- kernel vectors at `x = y + s w` -/
theorem ker_x (s : ℂ) {h : V} (hh : P.InPencil h) : τ (y + s • P.w) h = 0 := by
  have hA := P.D.alt
  obtain ⟨h1, h2⟩ := hh.sub (P := P)
  have e : h = (h - P.κ h • P.w) + P.κ h • P.w := by abel
  have hBx : τ (y + s • P.w) = P.B s := by rw [map_add, map_smul]; rfl
  refine LinearMap.ext fun v => ?_
  have k1 : τ P.w (h - P.κ h • P.w) v = 0 := by rw [hA.h12, P.D.kill h1 h2 P.hw]; simp
  have k2 : τ P.w P.w v = 0 := hA.self12 _ v
  rw [hBx, e, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, P.B_apply, P.B_apply, h1, P.hw]
  simp only [LinearMap.zero_apply, k1, k2]
  simp

/-- the responses -/
theorem resp_x (s : ℂ) (hs0 : s ≠ 0) (hs : (gramB (P.B s) P.b).det ≠ 0) (p : V) {h : V} (hh : P.InPencil h) :
    τ (y + s • P.w) (P.σ s p h) = τ p h := by
  obtain ⟨h1, h2⟩ := hh.sub (P := P)
  have hBx : τ (y + s • P.w) = P.B s := by rw [map_add, map_smul]; rfl
  have e : τ p h = τ p (h - P.κ h • P.w) + P.κ h • τ p P.w := by
    rw [map_sub, map_smul]; abel
  have hσ : P.σ s p h = resW (P.B s) P.b (τ p (h - P.κ h • P.w)) +
      P.κ h • (resW (P.B s) P.b (τ p P.w) - s⁻¹ • P.D.nu p) := by
    rw [σ, e, resW_add, resW_smul, smul_sub, smul_smul]
    rw [mul_comm]
    abel
  rw [hBx, hσ, map_add, map_smul, P.resp_H s hs p _ h1 h2, P.resp_w s hs0 hs p, ← e]

/-- **the Gram entries at `x`** -/
theorem gram_pencil (s : ℂ) (hs0 : s ≠ 0) (hs : (gramB (P.B s) P.b).det ≠ 0) (p q h h' : V) :
    τ (y + s • P.w) (P.σ s p h) (P.σ s q h') =
      P.W s (τ p h) (τ q h') + (P.κ h * P.κ h' * s⁻¹) * τ P.w (P.D.nu p) (P.D.nu q) := by
  have hBx : τ (y + s • P.w) = P.B s := by rw [map_add, map_smul]; rfl
  have e1 : P.B s (P.D.nu p) (P.D.nu q) = s * τ P.w (P.D.nu p) (P.D.nu q) := by
    rw [B_apply, P.D.ker_nu, LinearMap.zero_apply, zero_add]
  have t1 := P.rK s (τ p h) (P.D.nu q) (P.D.ker_nu q)
  have t2 := P.Ur s (τ q h') (P.D.nu p) (P.D.ker_nu p)
  rw [hBx, σ, σ]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, t1, t2, e1, resW_pair hs, W,
    smul_eq_mul]
  field_simp
  ring

theorem continuousAt_W (f f' : V →ₗ[ℂ] ℂ) : ContinuousAt (fun s => P.W s f f') 0 := by
  have hb0 : (gramB (τ y) P.b).det ≠ 0 := P.hb0
  exact tendsto_finsetSum _ fun j _ =>
    (continuousAt_cW (τ y) (τ P.w) hb0 f' j).mul continuousAt_const

theorem W_zero (f f' : V →ₗ[ℂ] ℂ) : P.W 0 f f' = τ y (resW (τ y) P.b f) (resW (τ y) P.b f') := by
  have hb0 : (gramB (τ y) P.b).det ≠ 0 := P.hb0
  rw [W, resW_pair hb0, B_zero]

/-- **the limit**: with `T`-responses -/
theorem tendsto_W {f f' : V →ₗ[ℂ] ℂ} (hf : ∀ h, τ y h = 0 → nrm τ u h = 0 → f h = 0)
    (hf' : ∀ h, τ y h = 0 → nrm τ u h = 0 → f' h = 0) {r r' : V} (hr : P.D.TResp_Q f r)
    (hr' : P.D.TResp_Q f' r') : Tendsto (fun s => P.W s f f') (𝓝 0) (𝓝 (τ y r r')) := by
  have h := (P.continuousAt_W f f').tendsto
  rwa [W_zero, P.D.pair_tresp_Q P.hbN P.hb0 P.hdec hf hf' hr hr'] at h

/-- the block stays nonsingular, and the kernel drops by two, for small `s ≠ 0` -/
theorem eventually_good : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (gramB (P.B s) P.b).det ≠ 0 ∧
    finrank ℂ (LinearMap.ker (τ (y + s • P.w))) + 2 = finrank ℂ (LinearMap.ker (τ y)) := by
  have hb0 : (gramB (τ y) P.b).det ≠ 0 := P.hb0
  have hdc : ∀ᶠ s in 𝓝 (0 : ℂ), (gramB (P.B s) P.b).det ≠ 0 :=
    (continuousAt_gramB_det (b := P.b) (τ y) (τ P.w)).continuousAt.eventually_ne (by simpa [gramB] using hb0)
  have ha : P.a₀ ≠ 0 := fun h => P.ha (by rw [h]; rfl)
  filter_upwards [hdc.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs0
  refine ⟨hs, P.D.finrank_ker_pencil P.hbN P.hdec ha hs0 ?_⟩
  show (Matrix.of fun i j => τ (y + s • P.w) (P.b i) (P.b j)).det ≠ 0
  have : τ (y + s • P.w) = P.B s := by rw [map_add, map_smul]; rfl
  rw [this]; exact hs

end PencilData

end S3Q
