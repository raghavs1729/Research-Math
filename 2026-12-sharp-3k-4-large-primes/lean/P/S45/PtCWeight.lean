import P.S45.Chart4Tri
import P.S45.PtCJoint

/-!
# S45/PtCWeight — the joint operator `P⁻¹Q` on the weight spaces, and block structures from a quotient

`weight_block`: for a set `S` of operators generating a nilpotent Lie algebra on `V`, commuting `a₀, a₁` in it with
`P = 1 + a₁` injective, and `b` with `P b = a₀ + β a₁`: every generalized weight space `V^χ` is `b`-invariant and
`b − λ_χ` is nilpotent on it, `λ_χ = (χ(a₀) + β χ(a₁)) / (1 + χ(a₁))` (`lem:w2-leaves`, "Nearby points": the joint
operator `A_{x'}^{-1}(A_{g₀} + βA_{w'})` is triangular on `V^χ` with the single eigenvalue `λ_χ(g')`). The proof uses
only that `a₀ + βa₁ − λ a₁` lies in the Lie algebra and has weight `λ`; no simultaneous triangularization.

`BlockData.of_quotient`: a block structure on `E` from independent spanning subspaces of `E ⧸ K`.
-/

open Module

set_option linter.deprecated false

noncomputable section

namespace Circle

namespace S45

attribute [local instance 100] LieRing.ofAssociativeRing

section Weights

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

variable (S : Set (Module.End ℂ V)) [hnil : LieRing.IsNilpotent (lieGen S)]

set_option maxHeartbeats 800000 in
/-- **the joint operator on a weight space** -/
theorem weight_block {a₀ a₁ : Module.End ℂ V} (h₀ : a₀ ∈ lieGen S) (h₁ : a₁ ∈ lieGen S)
    (hcomm : a₀ * a₁ = a₁ * a₀) (hP : Function.Injective (1 + a₁ : Module.End ℂ V)) {b : Module.End ℂ V} {β : ℂ}
    (hb : (1 + a₁) * b = a₀ + β • a₁) (χ : LieModule.Weight ℂ (lieGen S) V) :
    (∀ m ∈ (LieModule.genWeightSpace V χ : Submodule ℂ V), b m ∈ (LieModule.genWeightSpace V χ : Submodule ℂ V)) ∧
    ∃ n : ℕ, ∀ m ∈ (LieModule.genWeightSpace V χ : Submodule ℂ V),
      ((b - ((χ ⟨a₀, h₀⟩ + β * χ ⟨a₁, h₁⟩) / (1 + χ ⟨a₁, h₁⟩)) • (1 : Module.End ℂ V)) ^ n) m = 0 := by
  set U : Submodule ℂ V := (LieModule.genWeightSpace V χ : Submodule ℂ V) with hU
  set P : Module.End ℂ V := 1 + a₁ with hPdef
  have hmem : ∀ (s : Module.End ℂ V) (_ : s ∈ lieGen S) (m : V), m ∈ U → s m ∈ U := fun s hs m hm => by
    have := (LieModule.genWeightSpace V χ).lie_mem (x := ⟨s, hs⟩) hm
    have h' : s m ∈ LieModule.genWeightSpace V χ := by simpa using this
    exact h'
  have hnilx : ∀ (s : Module.End ℂ V) (hs : s ∈ lieGen S) (m : V), m ∈ U →
      (((s - χ ⟨s, hs⟩ • (1 : Module.End ℂ V)) ^ finrank ℂ V) m = 0) := fun s hs m hm => by
    obtain ⟨k, hk⟩ := (LieModule.mem_genWeightSpace V χ m).1 hm ⟨s, hs⟩
    have hk' : m ∈ LinearMap.ker ((s - χ ⟨s, hs⟩ • (1 : Module.End ℂ V)) ^ k) := by
      rw [LinearMap.mem_ker]; simpa using hk
    exact LinearMap.mem_ker.1 (Module.End.ker_pow_le_ker_pow_finrank _ k hk')
  have hlin := (tri_weights S).2.2.2 χ
  have hPpow : ∀ n : ℕ, Function.Injective (P ^ n : Module.End ℂ V) := fun n => by
    rw [Module.End.coe_pow]; exact hP.iterate n
  -- `P` preserves `U` and is bijective on it
  have hPU : ∀ m ∈ U, P m ∈ U := fun m hm => by
    have := U.add_mem hm (hmem a₁ h₁ m hm)
    simpa [hPdef] using this
  have hsurj : ∀ u ∈ U, ∃ m ∈ U, P m = u := by
    have hinj : Function.Injective (P.restrict hPU) := fun x y hxy => by
      apply Subtype.ext; apply hP
      have := congrArg Subtype.val hxy
      simpa using this
    have hs := LinearMap.injective_iff_surjective.1 hinj
    intro u hu
    obtain ⟨m, hm⟩ := hs ⟨u, hu⟩
    exact ⟨m.1, m.2, by have := congrArg Subtype.val hm; simpa using this⟩
  have hQU : ∀ m ∈ U, (a₀ + β • a₁) m ∈ U := fun m hm => by
    have := U.add_mem (hmem a₀ h₀ m hm) (U.smul_mem β (hmem a₁ h₁ m hm))
    simpa using this
  have hbU : ∀ m ∈ U, b m ∈ U := fun m hm => by
    obtain ⟨m', hm', e⟩ := hsurj _ (hQU m hm)
    have : P m' = P (b m) := by
      rw [e, ← hb]; rfl
    rw [← hP this]; exact hm'
  refine ⟨hbU, finrank ℂ V, fun m hm => ?_⟩
  -- `1 + χ(a₁) ≠ 0`
  have hp' : 1 + χ ⟨a₁, h₁⟩ ≠ 0 := by
    intro h0
    obtain ⟨m₀, hm₀, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show U ≠ ⊥ from fun h => LieModule.Weight.genWeightSpace_ne_bot V χ (by
        rw [← LieSubmodule.toSubmodule_eq_bot]; exact h))
    have h1 := hnilx a₁ h₁ m₀ hm₀
    have e : a₁ - χ ⟨a₁, h₁⟩ • (1 : Module.End ℂ V) = P := by
      have : χ ⟨a₁, h₁⟩ = -1 := by linear_combination h0
      rw [this, hPdef]; simp [add_comm]
    rw [e] at h1
    exact hne (hPpow _ (by rw [h1, map_zero]))
  set lam : ℂ := (χ ⟨a₀, h₀⟩ + β * χ ⟨a₁, h₁⟩) / (1 + χ ⟨a₁, h₁⟩) with hlam
  have hlam' : lam * (1 + χ ⟨a₁, h₁⟩) = χ ⟨a₀, h₀⟩ + β * χ ⟨a₁, h₁⟩ := by
    rw [hlam]; field_simp
  -- the element `x = a₀ + (β − lam) a₁` of the Lie algebra has weight `lam`
  have hxm : a₀ + (β - lam) • a₁ ∈ lieGen S := (lieGen S).add_mem h₀ ((lieGen S).smul_mem _ h₁)
  have hχx : χ ⟨a₀ + (β - lam) • a₁, hxm⟩ = lam := by
    have e : (⟨a₀ + (β - lam) • a₁, hxm⟩ : lieGen S) = ⟨a₀, h₀⟩ + (β - lam) • ⟨a₁, h₁⟩ := rfl
    rw [e, (hlin _ _).1, (hlin ⟨a₁, h₁⟩ ⟨a₁, h₁⟩).2.2]
    linear_combination -hlam'
  -- `P` commutes with `b`
  have hQP : (a₀ + β • a₁) * P = P * (a₀ + β • a₁) := by
    rw [hPdef]
    simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, hcomm]
    module
  have hPb : P * b = b * P := by
    refine LinearMap.ext fun u => hP ?_
    have h1 : P ((P * b) u) = (P * (a₀ + β • a₁)) u := by rw [← hb]; rfl
    have h2 : P ((b * P) u) = ((a₀ + β • a₁) * P) u := by rw [← hb]; rfl
    rw [h1, h2, hQP]
  have hxe : (a₀ + (β - lam) • a₁) - χ ⟨a₀ + (β - lam) • a₁, hxm⟩ • (1 : Module.End ℂ V) =
      P * (b - lam • (1 : Module.End ℂ V)) := by
    rw [hχx, mul_sub, hb, hPdef]
    simp only [mul_smul_comm, mul_one, sub_smul, smul_add]
    abel
  have hcm : Commute P (b - lam • (1 : Module.End ℂ V)) := by
    show P * (b - lam • (1 : Module.End ℂ V)) = (b - lam • (1 : Module.End ℂ V)) * P
    rw [mul_sub, sub_mul, hPb]; simp
  have h1 := hnilx _ hxm m hm
  rw [hxe, hcm.mul_pow] at h1
  exact hPpow _ (by rw [map_zero]; exact h1)

end Weights

/-- **a block structure from a decomposition of the quotient** -/
theorem BlockData.of_quotient {E : Type*} [AddCommGroup E] [Module ℂ E] {H K : Submodule ℂ E} (hHK : H ≤ K)
    {ι : Type*} {B : ι → Module.End ℂ E} {β : ι → ℂ} (BH : ∀ i, ∀ h ∈ H, B i h ∈ H)
    (BK : ∀ i, ∀ k ∈ K, B i k - β i • k ∈ H) (hB : ∀ i, K ≤ K.comap (B i))
    {X : Type*} (U : X → Submodule ℂ (E ⧸ K)) (hind : iSupIndep U) (htop : ⨆ χ, U χ = ⊤) (lam : X → ι → ℂ)
    (hBU : ∀ i χ, ∀ m ∈ U χ, K.mapQ K (B i) (hB i) m ∈ U χ)
    (hnil : ∀ i χ, ∃ n : ℕ, ∀ m ∈ U χ,
      ((K.mapQ K (B i) (hB i) - lam χ i • (1 : Module.End ℂ (E ⧸ K))) ^ n) m = 0) :
    BlockData H K B β (fun χ => (U χ).comap K.mkQ) lam := by
  have hmap : ∀ χ, ((U χ).comap K.mkQ).map K.mkQ = U χ := fun χ =>
    Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective K) _
  have hsub : ∀ i (c : ℂ), K ≤ K.comap (B i - c • (1 : Module.End ℂ E)) := fun i c k hk => by
    have := K.sub_mem (hB i hk) (K.smul_mem c hk)
    simpa using this
  have hq : ∀ i (c : ℂ) (n : ℕ) (d : E), K.mkQ (((B i - c • (1 : Module.End ℂ E)) ^ n) d) =
      ((K.mapQ K (B i) (hB i) - c • (1 : Module.End ℂ (E ⧸ K))) ^ n) (K.mkQ d) := by
    intro i c n d
    have e : K.mapQ K (B i - c • (1 : Module.End ℂ E)) (hsub i c) =
        K.mapQ K (B i) (hB i) - c • (1 : Module.End ℂ (E ⧸ K)) := by
      refine LinearMap.ext fun u => ?_
      induction u using Submodule.Quotient.induction_on with
      | H u => simp [Submodule.mapQ_apply]
    rw [← e, ← Submodule.mapQ_pow K (hsub i c) n]
    rfl
  refine ⟨hHK, BH, BK, fun χ k hk => ?_, ?_, ?_, fun i χ d hd => ?_, fun i χ => ?_⟩
  · show K.mkQ k ∈ U χ
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).2 hk]; exact zero_mem _
  · simpa only [hmap] using hind
  · have h1 : (K ⊔ ⨆ χ, (U χ).comap K.mkQ) = Submodule.comap K.mkQ (Submodule.map K.mkQ (⨆ χ, (U χ).comap K.mkQ)) := by
      rw [Submodule.comap_map_mkQ]
    rw [h1, Submodule.map_iSup]
    simp only [hmap, htop, Submodule.comap_top]
  · exact hBU i χ _ hd
  · obtain ⟨n, hn⟩ := hnil i χ
    refine ⟨n, fun d hd => ?_⟩
    rw [← Submodule.Quotient.mk_eq_zero K]
    exact (hq i (lam χ i) n d).trans (hn _ hd)

end S45

end Circle
