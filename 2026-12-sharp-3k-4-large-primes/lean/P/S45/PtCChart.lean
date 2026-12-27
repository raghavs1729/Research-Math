import P.S45.Chart4TriChart
import P.S45.PtBlock
import P.S45.PtCWeight

/-!
# S45/PtCChart — the block structure at a point `x' = y + k` of the chart (`lem:w2-leaves`, "Nearby points")

At a chart point `(t, v)` with `PtFacts`, `ChartTriFacts` and B4.2 (`TriNilpAt`), and `k ∈ K` with `ν(k) ≠ 0` and
`I + A_k` injective modulo `K`: for every `g' ∈ ker L_t(y + k)` and every operator `B` representing `g'` at `y + k`
(`τ(y + k, B u, p) = τ(g', u, p)`):
* `chart_block_one`: `g' = h₀ + βk`; `B` preserves `K` and `B − β` maps `K` into `ker L_t(y + k)`; on `D/K`,
  `(1 + Ā_k) B̄ = Ā_{h₀} + β Ā_k`; hence every generalized weight space of the Lie algebra of B4.2 is `B̄`-invariant
  and `B̄` has a single eigenvalue on it (`weight_block`, with `ChartTriFacts.comm_H0`);
* `chart_blockData`: the `BlockData` with `H = ker L_t(y + k)`, `K = K_y`, all such pairs `(g', B)`, and the blocks
  `W χ` = preimages of the weight spaces.
-/

open Matrix Module

set_option linter.deprecated false

noncomputable section

namespace Circle

namespace S45

open S3

attribute [local instance 100] LieRing.ofAssociativeRing

variable {m₁ m₂ m₃ : ℕ} {G : FocalChart m₁ m₂ m₃} {T : Trio m₁ m₂ m₃} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} {ρ : ℂ}
  {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} {A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}

/-- the pairs (element of `ker L_t(y + k)`, operator representing it at `y + k`) -/
def ChIdx (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v k : Idx m₁ m₂ m₃ → ℂ) : Type :=
  {i : (Idx m₁ m₂ m₃ → ℂ) × Module.End ℂ (Idx m₁ m₂ m₃ → ℂ) //
    i.1 ∈ LinearMap.ker (T.Lt t (G.y t v + k)).mulVecLin ∧
    ∀ u p, tri (T.tauExp t) (G.y t v + k) (i.2 u) p = tri (T.tauExp t) i.1 u p}

set_option maxHeartbeats 1600000 in
/-- one representing operator at `y + k` -/
theorem chart_block_one (F : PtFacts G T t v ρ) (CF : ChartTriFacts G T t v ρ vs A)
    [hnil : LieRing.IsNilpotent (lieGen (triOps G T t v ρ))]
    {k : Idx m₁ m₂ m₃ → ℂ} (hk : k ∈ G.Kker T t v) (hνk : G.nu t v k ≠ 0)
    {Ak : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)} (hAk : G.Represents T t v ρ k Ak)
    (hinv : ∀ z, z + Ak z ∈ G.Kker T t v → z ∈ G.Kker T t v)
    {g' : Idx m₁ m₂ m₃ → ℂ} {B : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}
    (hg' : g' ∈ LinearMap.ker (T.Lt t (G.y t v + k)).mulVecLin)
    (hB : ∀ u p, tri (T.tauExp t) (G.y t v + k) (B u) p = tri (T.tauExp t) g' u p) :
    ∃ (β : ℂ) (hBK : Ksub G T t v ≤ (Ksub G T t v).comap B),
      (∀ k₁ ∈ Ksub G T t v, B k₁ - β • k₁ ∈ LinearMap.ker (T.Lt t (G.y t v + k)).mulVecLin) ∧
      ∀ χ : LieModule.Weight ℂ (lieGen (triOps G T t v ρ)) ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v),
        ∃ l : ℂ,
          (∀ m ∈ (LieModule.genWeightSpace ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) χ :
              Submodule ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v)),
            (Ksub G T t v).mapQ (Ksub G T t v) B hBK m ∈
              (LieModule.genWeightSpace ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) χ :
                Submodule ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v))) ∧
          ∃ n : ℕ, ∀ m ∈ (LieModule.genWeightSpace ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) χ :
              Submodule ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v)),
            (((Ksub G T t v).mapQ (Ksub G T t v) B hBK -
              l • (1 : Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v))) ^ n) m = 0 := by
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
  refine ⟨β, hBK, hBKmem, ?_⟩
  have h₀K : h₀ ∈ G.Kker T t v := h₀H.1
  have h₀T : h₀ ∈ G.Ttan t v := h₀H.2
  obtain ⟨A₀, hA₀⟩ := CF.hrep h₀ h₀K
  set a₀ := CF.opq h₀K hA₀ with ha₀
  set a₁ := CF.opq hk hAk with ha₁
  set b := (Ksub G T t v).mapQ (Ksub G T t v) B hBK with hb
  have ha₀m : a₀ ∈ lieGen (triOps G T t v ρ) :=
    LieSubalgebra.subset_lieSpan ⟨h₀, h₀K, A₀, CF.rep_le h₀K hA₀, hA₀, rfl⟩
  have ha₁m : a₁ ∈ lieGen (triOps G T t v ρ) :=
    LieSubalgebra.subset_lieSpan ⟨k, hk, Ak, CF.rep_le hk hAk, hAk, rfl⟩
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
  intro χ
  obtain ⟨h1, n, h2⟩ := weight_block (triOps G T t v ρ) ha₀m ha₁m (CF.comm_H0 h₀K h₀T hk hA₀ hAk) hP hPb χ
  exact ⟨_, h1, n, h2⟩

set_option maxHeartbeats 1600000 in
/-- **the block structure at `x' = y + k`** -/
theorem chart_blockData (F : PtFacts G T t v ρ) (CF : ChartTriFacts G T t v ρ vs A)
    [hnil : LieRing.IsNilpotent (lieGen (triOps G T t v ρ))]
    {k : Idx m₁ m₂ m₃ → ℂ} (hk : k ∈ G.Kker T t v) (hνk : G.nu t v k ≠ 0)
    {Ak : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)} (hAk : G.Represents T t v ρ k Ak)
    (hinv : ∀ z, z + Ak z ∈ G.Kker T t v → z ∈ G.Kker T t v) :
    ∃ (β : ChIdx G T t v k → ℂ)
      (lam : LieModule.Weight ℂ (lieGen (triOps G T t v ρ)) ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) →
        ChIdx G T t v k → ℂ),
      BlockData (LinearMap.ker (T.Lt t (G.y t v + k)).mulVecLin) (Ksub G T t v)
        (fun i : ChIdx G T t v k => i.1.2) β
        (fun χ : LieModule.Weight ℂ (lieGen (triOps G T t v ρ)) ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) =>
          (LieModule.genWeightSpace ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) χ :
            Submodule ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v)).comap (Ksub G T t v).mkQ) lam := by
  choose β hBK hK hW using fun i : ChIdx G T t v k => chart_block_one F CF hk hνk hAk hinv i.2.1 i.2.2
  choose lam hU hn using hW
  have hHK : LinearMap.ker (T.Lt t (G.y t v + k)).mulVecLin ≤ Ksub G T t v := by
    intro g hg
    obtain ⟨h₀', h₀'H, β', rfl⟩ := (F.mem_ker_iff_block hk hνk hAk hinv g).1 hg
    exact (Ksub G T t v).add_mem h₀'H.1 ((Ksub G T t v).smul_mem _ hk)
  have hBH : ∀ i : ChIdx G T t v k, ∀ h ∈ LinearMap.ker (T.Lt t (G.y t v + k)).mulVecLin,
      i.1.2 h ∈ LinearMap.ker (T.Lt t (G.y t v + k)).mulVecLin := fun i h hh => by
    have := Submodule.add_mem _ (hK i h (hHK hh)) (Submodule.smul_mem _ (β i) hh)
    simpa using this
  have hw := tri_weights (triOps G T t v ρ)
  refine ⟨β, fun χ i => lam i χ, BlockData.of_quotient hHK hBH hK hBK
    (fun χ : LieModule.Weight ℂ (lieGen (triOps G T t v ρ)) ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) =>
      (LieModule.genWeightSpace ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) χ :
        Submodule ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v))) ?_ hw.1 _ (fun i χ => hU i χ) (fun i χ => hn i χ)⟩
  exact hw.2.1.comp (f := fun χ : LieModule.Weight ℂ (lieGen (triOps G T t v ρ))
    ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) => (χ : lieGen (triOps G T t v ρ) → ℂ)) DFunLike.coe_injective

end S45

end Circle
