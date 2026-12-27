import P.S45.CIActAlg
import P.S45.PtCChart

/-!
# S45/CIActBlock — the joint operators at `x = y + w` on `V = D/K`, without B4.2 (gap_Act, piece A2)

* `chart_block_eqC`: `chart_block_one` (PtCChart) up to the identity `(1 + Ā_w) B̄ = Ā_{h₀} + β Ā_w`
  (`w2-a7` l.204–216: the joint operators at `x` are `β` on `K/H_x` and `(I + A)⁻¹(A_{g₀} + βA)` on `V`), with the
  nilpotency hypothesis B4.2 removed (it is used only after that identity).
* `Iso.eigen_of_quot`: for commuting `a₀, a₁` with `P = 1 + a₁` injective and `P b = a₀ + β a₁`, on the joint
  generalized eigenspace of `(a₀, a₁)` for `(ψ₀, μ₁)` the operator `b` has the single eigenvalue
  `(ψ₀ + β μ₁)/(1 + μ₁)` (and `1 + μ₁ ≠ 0` if that space is nonzero).
-/

open Module Matrix

noncomputable section

namespace Circle

namespace S45

open S3

attribute [local instance 100] LieRing.ofAssociativeRing

variable {m₁ m₂ m₃ : ℕ} {G : FocalChart m₁ m₂ m₃} {T : Trio m₁ m₂ m₃} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} {ρ : ℂ}
  {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} {A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}

set_option maxHeartbeats 1600000 in
/-- one representing operator at `y + k`, without B4.2 (copy of the first half of `chart_block_one`) -/
theorem chart_block_eqC (F : PtFacts G T t v ρ) (CF : ChartTriFacts G T t v ρ vs A)
    {k : Idx m₁ m₂ m₃ → ℂ} (hk : k ∈ G.Kker T t v) (hνk : G.nu t v k ≠ 0)
    {Ak : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)} (hAk : G.Represents T t v ρ k Ak)
    (hinv : ∀ z, z + Ak z ∈ G.Kker T t v → z ∈ G.Kker T t v)
    {g' : Idx m₁ m₂ m₃ → ℂ} {B : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}
    (hg' : g' ∈ LinearMap.ker (T.Lt t (G.y t v + k)).mulVecLin)
    (hB : ∀ u p, tri (T.tauExp t) (G.y t v + k) (B u) p = tri (T.tauExp t) g' u p) :
    ∃ (h₀ : Idx m₁ m₂ m₃ → ℂ) (h₀H : h₀ ∈ G.H0 T t v) (β : ℂ), g' = h₀ + β • k ∧
      ∃ (A₀ : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)) (hA₀ : G.Represents T t v ρ h₀ A₀)
        (hBK : Ksub G T t v ≤ (Ksub G T t v).comap B),
      (∀ k₁ ∈ Ksub G T t v, B k₁ - β • k₁ ∈ LinearMap.ker (T.Lt t (G.y t v + k)).mulVecLin) ∧
      ((1 : Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v)) + CF.opq hk hAk) * (Ksub G T t v).mapQ (Ksub G T t v) B hBK = CF.opq h₀H.1 hA₀ + β • CF.opq hk hAk ∧
      Function.Injective ((1 : Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v)) + CF.opq hk hAk) := by
  obtain ⟨h₀, h₀H, β, rfl⟩ := (F.mem_ker_iff_block hk hνk hAk hinv g').1 hg'
  have hBKmem : ∀ k₁ ∈ Ksub G T t v, B k₁ - β • k₁ ∈ LinearMap.ker (T.Lt t (G.y t v + k)).mulVecLin := by
    intro k₁ hk₁
    rw [mem_ker_iff]
    refine LinearMap.ext fun q => ?_
    have h1 := F.eigen_K (w := k) h₀H hk₁ β q
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    rw [hB k₁ q, h1]; ring
  have hHK : LinearMap.ker (T.Lt t (G.y t v + k)).mulVecLin ≤ Ksub G T t v := by
    intro g hg
    obtain ⟨h₀', h₀'H, β', rfl⟩ := (F.mem_ker_iff_block hk hνk hAk hinv g).1 hg
    exact (Ksub G T t v).add_mem h₀'H.1 ((Ksub G T t v).smul_mem _ hk)
  have hBK : Ksub G T t v ≤ (Ksub G T t v).comap B := fun k₁ hk₁ => by
    have := (Ksub G T t v).add_mem (hHK (hBKmem k₁ hk₁)) ((Ksub G T t v).smul_mem β hk₁)
    simpa using this
  have h₀K : h₀ ∈ G.Kker T t v := h₀H.1
  have h₀T : h₀ ∈ G.Ttan t v := h₀H.2
  obtain ⟨A₀, hA₀⟩ := CF.hrep h₀ h₀K
  set a₀ := CF.opq h₀K hA₀ with ha₀
  set a₁ := CF.opq hk hAk with ha₁
  set b := (Ksub G T t v).mapQ (Ksub G T t v) B hBK with hb
  have hPb : (1 + a₁) * b = a₀ + β • a₁ := by
    refine LinearMap.ext fun m => ?_
    induction m using Submodule.Quotient.induction_on with
    | H u =>
      show Submodule.Quotient.mk (B u) + a₁ (Submodule.Quotient.mk (B u)) =
        a₀ (Submodule.Quotient.mk u) + β • a₁ (Submodule.Quotient.mk u)
      rw [ha₁, ha₀, CF.opq_mk, CF.opq_mk, CF.opq_mk, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
        ← Submodule.Quotient.mk_add, CF.mk_eq_iff]
      refine (F.rad _).1 fun p => ?_
      obtain ⟨kp, hkp, hνkp⟩ := F.onto (G.nu t v p)
      set q := p - kp with hq
      have hq0 : G.nu t v q = 0 := by
        show S45.nuL G t v (p - kp) = 0
        rw [map_sub, S45.nuL_apply, S45.nuL_apply, hνkp, sub_self]
      have hp : p = q + kp := by rw [hq]; abel
      show ωL G T t v ρ _ p = 0
      rw [hp, map_add]
      have e2 : ωL G T t v ρ (B u + Ak (B u) - (A₀ u + β • Ak u)) kp = 0 := CF.ωth_K_right _ hkp
      rw [e2, add_zero]
      simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul]
      have e3 : ωL G T t v ρ (Ak (B u)) q = G.theta T t v ρ k (B u) q := hAk (B u) q
      have e4 : ωL G T t v ρ (A₀ u) q = G.theta T t v ρ h₀ u q := hA₀ u q
      have e5 : ωL G T t v ρ (Ak u) q = G.theta T t v ρ k u q := hAk u q
      have e6 : ωL G T t v ρ (B u) q = G.theta T t v ρ (G.y t v) (B u) q := rfl
      rw [e3, e4, e5, e6, S3.theta_eq, S3.theta_eq, S3.theta_eq, S3.theta_eq, hq0]
      simp only [det3_zero3, mul_zero, sub_zero]
      have e := hB u q
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at e
      have ht := F.ht
      field_simp
      linear_combination e
  have hP : Function.Injective (1 + a₁ : Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    induction m using Submodule.Quotient.induction_on with
    | H z =>
      have h1 : (Submodule.Quotient.mk (z + Ak z) : (Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) = 0 := by
        rw [Submodule.Quotient.mk_add]; exact hm
      rw [Submodule.Quotient.mk_eq_zero] at h1 ⊢
      exact hinv z h1
  exact ⟨h₀, h₀H, β, rfl, A₀, hA₀, hBK, hBKmem, hPb, hP⟩

namespace Iso

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem pow_add_apply_eq_zero {X Y : End ℂ V} (hXY : Commute X Y) {u : V} {i j : ℕ} (hi : (X ^ i) u = 0)
    (hj : (Y ^ j) u = 0) : ((X + Y) ^ (i + j)) u = 0 := by
  rw [hXY.add_pow, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [Finset.mem_range] at hm
  rw [Module.End.mul_apply, Module.End.natCast_apply]
  suffices h : (X ^ m * Y ^ (i + j - m)) u = 0 by rw [map_nsmul, h, smul_zero]
  rw [Module.End.mul_apply]
  by_cases him : i ≤ m
  · have h1 : (X ^ m) ((Y ^ (i + j - m)) u) = (Y ^ (i + j - m)) ((X ^ m) u) := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ((hXY.pow_pow m (i + j - m))).eq]
    rw [h1, show m = (m - i) + i by omega, pow_add, Module.End.mul_apply, hi, map_zero, map_zero]
  · rw [show i + j - m = (i + j - m - j) + j by omega, pow_add, Module.End.mul_apply, hj, map_zero, map_zero]

/-- **the joint operator on a joint generalized eigenspace of a commuting pair** -/
theorem eigen_of_P [FiniteDimensional ℂ V] {a₀ a₁ b : End ℂ V} (hc : Commute a₀ a₁)
    (hP : Function.Injective ((1 : End ℂ V) + a₁)) {β : ℂ} (hb : ((1 : End ℂ V) + a₁) * b = a₀ + β • a₁) {ψ₀ μ₁ : ℂ} {u : V}
    {k₀ k₁ : ℕ} (hu₀ : ((a₀ - ψ₀ • (1 : End ℂ V)) ^ k₀) u = 0) (hu₁ : ((a₁ - μ₁ • (1 : End ℂ V)) ^ k₁) u = 0) :
    (u ≠ 0 → 1 + μ₁ ≠ 0) ∧
      ((b - ((ψ₀ + β * μ₁) / (1 + μ₁)) • (1 : End ℂ V)) ^ (k₀ + k₁)) u = 0 := by
  set P : End ℂ V := 1 + a₁ with hPdef
  have hPinj : ∀ n : ℕ, Function.Injective (P ^ n) := fun n => by
    rw [Module.End.coe_pow]; exact hP.iterate n
  have hPb : Commute P b := by
    have hPa : P * a₁ = a₁ * P := by simp [hPdef, add_mul, mul_add]
    have h1 : P * (b * a₁) = P * (a₁ * b) := by
      calc P * (b * a₁) = (P * b) * a₁ := (mul_assoc _ _ _).symm
        _ = (a₀ + β • a₁) * a₁ := by rw [hb]
        _ = a₁ * (a₀ + β • a₁) := by rw [add_mul, mul_add, hc.eq, smul_mul_assoc, mul_smul_comm]
        _ = a₁ * (P * b) := by rw [hb]
        _ = P * (a₁ * b) := by rw [← mul_assoc, ← hPa, mul_assoc]
    have h2 : b * a₁ = a₁ * b := LinearMap.ext fun x => hP (by
      have := LinearMap.congr_fun h1 x; simpa [Module.End.mul_apply] using this)
    show P * b = b * P
    rw [hPdef, add_mul, mul_add, one_mul, mul_one, h2]
  set N₀ := a₀ - ψ₀ • (1 : End ℂ V)
  set N₁ := a₁ - μ₁ • (1 : End ℂ V)
  have hN : Commute N₀ N₁ := by
    simp only [N₀, N₁]
    exact (hc.sub_right (Commute.smul_right (Commute.one_right a₀) μ₁)).sub_left
      ((Commute.smul_left (Commute.one_left a₁) ψ₀).sub_right (Commute.smul_right (Commute.one_right _) μ₁))
  refine ⟨fun hu0 hμ => hu0 ?_, ?_⟩
  · have hPN : P = N₁ := by
      simp only [hPdef, N₁]
      rw [show μ₁ = -1 by linear_combination hμ]
      simp [neg_smul, sub_neg_eq_add, add_comm]
    exact hPinj k₁ (by rw [map_zero, hPN, hu₁])
  · set lam := (ψ₀ + β * μ₁) / (1 + μ₁)
    by_cases hu0 : u = 0
    · rw [hu0, map_zero]
    have hμ : 1 + μ₁ ≠ 0 := by
      intro hμ
      have hPN : P = N₁ := by
        simp only [hPdef, N₁]
        rw [show μ₁ = -1 by linear_combination hμ]
        simp [neg_smul, sub_neg_eq_add, add_comm]
      exact hu0 (hPinj k₁ (by rw [map_zero, hPN, hu₁]))
    have hkey : P * (b - lam • (1 : End ℂ V)) = N₀ + (β - lam) • N₁ := by
      rw [mul_sub, hb, mul_smul_comm, mul_one]
      simp only [hPdef, N₀, N₁, add_smul, smul_sub, sub_smul, smul_smul]
      have hl : lam * (1 + μ₁) = ψ₀ + β * μ₁ := by simp only [lam]; field_simp
      have : (lam • (1 : End ℂ V)) + lam • a₁ = (lam * (1 + μ₁)) • (1 : End ℂ V) + lam • (a₁ - μ₁ • 1) := by
        simp only [smul_sub, smul_smul, add_smul, mul_add, mul_one, one_smul]; abel
      rw [smul_add, this, hl]
      module
    have hcomm : Commute P (b - lam • (1 : End ℂ V)) := hPb.sub_right (Commute.smul_right (Commute.one_right P) lam)
    have h0 : ((N₀ + (β - lam) • N₁) ^ (k₀ + k₁)) u = 0 := by
      refine pow_add_apply_eq_zero (hN.smul_right _) hu₀ ?_
      rw [smul_pow, LinearMap.smul_apply, hu₁, smul_zero]
    rw [← hkey, hcomm.mul_pow, Module.End.mul_apply] at h0
    exact hPinj _ (by rw [h0, map_zero])

end Iso

end S45

end Circle
