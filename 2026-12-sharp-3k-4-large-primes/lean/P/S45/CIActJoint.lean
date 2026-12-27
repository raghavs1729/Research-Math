import P.S45.CIActBlock
import P.S45.PtCTrans
import P.S45.CIActTypes

/-!
# S45/CIActJoint — the block structure at `x = y + k` from the joint spaces of `{Ā_k} ∪ Z` (gap_Act, piece A3)

`chart_blockData` (PtCChart) builds the `BlockData` at `x = y + k` from the Lie weight spaces of B4.2
(`TriNilpAt`). Here the same `BlockData` with the joint generalized eigenspaces of the commuting family
`{Ā_k} ∪ Zq` on `V = D/K` as blocks (`Iso.exists_spectral`), with NO nilpotency input: on each block every operator
`B` representing an element `h₀ + βk` of `ker L_t(x)` has the single eigenvalue `(ψ(Ā_{h₀}) + βμ)/(1 + μ)`
(`chart_block_eqC`, `Iso.eigen_of_P`). `chart_blockDataJ`; with `types` this identifies the pointwise
joint spaces at `x` with the joint spaces of `{Ā_k} ∪ Z` (w2-a7 l.204–222).
-/

open Module Matrix

noncomputable section

namespace Circle

namespace S45

open S3 Iso

attribute [local instance 100] LieRing.ofAssociativeRing

variable {m₁ m₂ m₃ : ℕ} {G : FocalChart m₁ m₂ m₃} {T : Trio m₁ m₂ m₃} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} {ρ : ℂ}
  {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} {A : Fin 3 → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)}

/-- the commuting family `{Ā_k} ∪ Zq` on `D/K` -/
def famK (CF : ChartTriFacts G T t v ρ vs A) {k : Idx m₁ m₂ m₃ → ℂ} (hk : k ∈ G.Kker T t v)
    {Ak : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)} (hAk : G.Represents T t v ρ k Ak) :
    Option CF.Zq → Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v) :=
  fun o => o.elim (CF.opq hk hAk) (fun z => z.1)

theorem famK_comm (CF : ChartTriFacts G T t v ρ vs A) {k : Idx m₁ m₂ m₃ → ℂ} (hk : k ∈ G.Kker T t v)
    {Ak : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)} (hAk : G.Represents T t v ρ k Ak) :
    ∀ i j, Commute (famK CF hk hAk i) (famK CF hk hAk j) := by
  have hZ : ∀ z : CF.Zq, ∀ (g : Idx m₁ m₂ m₃ → ℂ) (hg : g ∈ G.Kker T t v) (B : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ))
      (hB : G.Represents T t v ρ g B), Commute z.1 (CF.opq hg hB) := by
    rintro ⟨Q, g', hg', hgT, B', hB', rfl⟩ g hg B hB
    exact CF.comm_H0 hg' hgT hg hB' hB
  rintro (_ | z) (_ | z')
  · exact Commute.refl _
  · exact (hZ z' k hk Ak hAk).symm
  · exact hZ z k hk Ak hAk
  · obtain ⟨Q, g', hg', hgT, B', hB', rfl⟩ := z'
    exact hZ z g' hg' B' hB'

set_option maxHeartbeats 1600000 in
/-- **the block structure at `x = y + k` from the joint spaces of `{Ā_k} ∪ Z`** (no B4.2) -/
theorem chart_blockDataJ (F : PtFacts G T t v ρ) (CF : ChartTriFacts G T t v ρ vs A)
    {k : Idx m₁ m₂ m₃ → ℂ} (hk : k ∈ G.Kker T t v) (hνk : G.nu t v k ≠ 0)
    {Ak : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)} (hAk : G.Represents T t v ρ k Ak)
    (hinv : ∀ z, z + Ak z ∈ G.Kker T t v → z ∈ G.Kker T t v) :
    ∃ (n : ℕ) (χ : Fin n → Option CF.Zq → ℂ) (β : ChIdx G T t v k → ℂ) (lam : Fin n → ChIdx G T t v k → ℂ),
      Function.Injective χ ∧ (∀ χ0, jsp (famK CF hk hAk) χ0 ≠ ⊥ → ∃ l, χ l = χ0) ∧
      BlockData (LinearMap.ker (T.Lt t (G.y t v + k)).mulVecLin) (Ksub G T t v)
        (fun i : ChIdx G T t v k => i.1.2) β
        (fun l => (jsp (famK CF hk hAk) (χ l)).comap (Ksub G T t v).mkQ) lam := by
  classical
  set f := famK CF hk hAk with hf
  have hcom := famK_comm CF hk hAk
  obtain ⟨n, χ, π, hinj, hex, p1, p2, p3, p4⟩ := exists_spectral f hcom
  choose h₀ h₀H β heq A₀ hA₀ hBK hBKmem hPb hP using fun (i : ChIdx G T t v k) =>
    chart_block_eqC F CF hk hνk hAk hinv i.2.1 i.2.2
  -- the eigenvalue of `B̄ i` on the block `l`
  have hZ0 : ∀ i : ChIdx G T t v k, CF.opq (h₀H i).1 (hA₀ i) ∈ CF.Zq := fun i =>
    ⟨h₀ i, (h₀H i).1, (h₀H i).2, A₀ i, hA₀ i, rfl⟩
  set lam : Fin n → ChIdx G T t v k → ℂ := fun l i =>
    (χ l (some ⟨_, hZ0 i⟩) + β i * χ l none) / (1 + χ l none) with hlam
  have hHK : LinearMap.ker (T.Lt t (G.y t v + k)).mulVecLin ≤ Ksub G T t v := by
    intro g hg
    obtain ⟨h₀', h₀'H, β', rfl⟩ := (F.mem_ker_iff_block hk hνk hAk hinv g).1 hg
    exact (Ksub G T t v).add_mem h₀'H.1 ((Ksub G T t v).smul_mem _ hk)
  have hBH : ∀ i : ChIdx G T t v k, ∀ h ∈ LinearMap.ker (T.Lt t (G.y t v + k)).mulVecLin,
      i.1.2 h ∈ LinearMap.ker (T.Lt t (G.y t v + k)).mulVecLin := fun i h hh => by
    have := Submodule.add_mem _ (hBKmem i h (hHK hh)) (Submodule.smul_mem _ (β i) hh)
    simpa using this
  -- `B̄ i` commutes with the family
  have hbcomm : ∀ (i : ChIdx G T t v k) (o : Option CF.Zq), Commute ((Ksub G T t v).mapQ (Ksub G T t v) i.1.2 (hBK i)) (f o) := by
    intro i o
    generalize hb : (Ksub G T t v).mapQ (Ksub G T t v) i.1.2 (hBK i) = b
    have hPb' := hPb i
    rw [hb] at hPb'
    generalize hR : CF.opq (h₀H i).1 (hA₀ i) + β i • CF.opq hk hAk = R at hPb'
    generalize hPdef : (1 : Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v)) + CF.opq hk hAk = P at hPb'
    have hP' := hP i
    rw [hPdef] at hP'
    have hPo : Commute P (f o) := by
      rw [← hPdef]; exact (Commute.one_left _).add_left (hcom none o)
    have hRo : Commute R (f o) := by
      rw [← hR]; exact (hcom (some ⟨_, hZ0 i⟩) o).add_left ((hcom none o).smul_left _)
    have h1 : P * (b * f o) = P * (f o * b) := by
      calc P * (b * f o) = (P * b) * f o := (mul_assoc _ _ _).symm
        _ = R * f o := by rw [hPb']
        _ = f o * R := hRo.eq
        _ = f o * (P * b) := by rw [hPb']
        _ = P * (f o * b) := by rw [← mul_assoc, ← hPo.eq, mul_assoc]
    refine LinearMap.ext fun m => hP' ?_
    have := LinearMap.congr_fun h1 m
    rwa [Module.End.mul_apply, Module.End.mul_apply] at this
  refine ⟨n, χ, β, lam, hinj, hex, BlockData.of_quotient hHK hBH hBKmem hBK
    (fun l => jsp f (χ l)) ?_ ?_ lam ?_ ?_⟩
  · exact (Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f
      (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcom j i) φ)).comp hinj
  · have htop : ⨆ χ0 : Option CF.Zq → ℂ, jsp f χ0 = ⊤ :=
      Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo f
        (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcom j i) φ)
        (fun i => Module.End.iSup_maxGenEigenspace_eq_top _)
    rw [eq_top_iff, ← htop]
    refine iSup_le fun χ0 => ?_
    by_cases h0 : jsp f χ0 = ⊥
    · rw [h0]; exact bot_le
    · obtain ⟨l, rfl⟩ := hex χ0 h0
      exact le_iSup (fun l => jsp f (χ l)) l
  · intro (i : ChIdx G T t v k) (l : Fin n) m hm
    have hm' : m ∈ jsp f (χ l) := hm
    show _ ∈ jsp f (χ l)
    exact (Submodule.mem_iInf _).2 fun o => Module.End.mapsTo_maxGenEigenspace_of_comm (hbcomm i o).symm _
      ((Submodule.mem_iInf _).1 hm' o)
  · intro (i : ChIdx G T t v k) (l : Fin n)
    obtain ⟨N₀, hN₀⟩ : ∃ N : ℕ, ∀ m ∈ jsp f (χ l), ((f (some ⟨_, hZ0 i⟩) -
        χ l (some ⟨_, hZ0 i⟩) • (1 : Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v))) ^ N) m = 0 := by
      refine ⟨(f (some ⟨_, hZ0 i⟩)).maxGenEigenspaceIndex (χ l (some ⟨_, hZ0 i⟩)), fun m hm => ?_⟩
      have := (Submodule.mem_iInf _).1 hm (some ⟨_, hZ0 i⟩)
      rw [Module.End.maxGenEigenspace_eq] at this
      exact LinearMap.mem_ker.1 (Module.End.mem_genEigenspace_nat.1 this)
    obtain ⟨N₁, hN₁⟩ : ∃ N : ℕ, ∀ m ∈ jsp f (χ l), ((f none -
        χ l none • (1 : Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v))) ^ N) m = 0 := by
      refine ⟨(f none).maxGenEigenspaceIndex (χ l none), fun m hm => ?_⟩
      have := (Submodule.mem_iInf _).1 hm none
      rw [Module.End.maxGenEigenspace_eq] at this
      exact LinearMap.mem_ker.1 (Module.End.mem_genEigenspace_nat.1 this)
    refine ⟨N₀ + N₁, fun m hm => ?_⟩
    exact (eigen_of_P (hcom (some ⟨_, hZ0 i⟩) none) (hP i) (hPb i) (hN₀ m hm) (hN₁ m hm)).2

set_option maxHeartbeats 1600000 in
/-- `chart_blockDataJ` with the eigenvalues made explicit: every pair `i` has first component `h₀ i + β i • k`
(`h₀ i ∈ H₀`, represented by `A₀ i`), and `lam l i = (χ_l(Ā_{h₀ i}) + β i χ_l(Ā_k))/(1 + χ_l(Ā_k))` -/
theorem chart_blockDataJF (F : PtFacts G T t v ρ) (CF : ChartTriFacts G T t v ρ vs A)
    {k : Idx m₁ m₂ m₃ → ℂ} (hk : k ∈ G.Kker T t v) (hνk : G.nu t v k ≠ 0)
    {Ak : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)} (hAk : G.Represents T t v ρ k Ak)
    (hinv : ∀ z, z + Ak z ∈ G.Kker T t v → z ∈ G.Kker T t v) :
    ∃ (n : ℕ) (χ : Fin n → Option CF.Zq → ℂ) (β : ChIdx G T t v k → ℂ) (lam : Fin n → ChIdx G T t v k → ℂ),
      Function.Injective χ ∧ (∀ χ0, jsp (famK CF hk hAk) χ0 ≠ ⊥ → ∃ l, χ l = χ0) ∧
      (∃ (h₀ : ChIdx G T t v k → Idx m₁ m₂ m₃ → ℂ) (A₀ : ChIdx G T t v k → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ))
        (hh : ∀ i, h₀ i ∈ G.H0 T t v) (hA : ∀ i, G.Represents T t v ρ (h₀ i) (A₀ i))
        (hZ : ∀ i, CF.opq (hh i).1 (hA i) ∈ CF.Zq),
        ∀ i, i.1.1 = h₀ i + β i • k ∧
          ∀ l, lam l i = (χ l (some ⟨_, hZ i⟩) + β i * χ l none) / (1 + χ l none)) ∧
      BlockData (LinearMap.ker (T.Lt t (G.y t v + k)).mulVecLin) (Ksub G T t v)
        (fun i : ChIdx G T t v k => i.1.2) β
        (fun l => (jsp (famK CF hk hAk) (χ l)).comap (Ksub G T t v).mkQ) lam := by
  classical
  set f := famK CF hk hAk with hf
  have hcom := famK_comm CF hk hAk
  obtain ⟨n, χ, π, hinj, hex, p1, p2, p3, p4⟩ := exists_spectral f hcom
  choose h₀ h₀H β heq A₀ hA₀ hBK hBKmem hPb hP using fun (i : ChIdx G T t v k) =>
    chart_block_eqC F CF hk hνk hAk hinv i.2.1 i.2.2
  -- the eigenvalue of `B̄ i` on the block `l`
  have hZ0 : ∀ i : ChIdx G T t v k, CF.opq (h₀H i).1 (hA₀ i) ∈ CF.Zq := fun i =>
    ⟨h₀ i, (h₀H i).1, (h₀H i).2, A₀ i, hA₀ i, rfl⟩
  set lam : Fin n → ChIdx G T t v k → ℂ := fun l i =>
    (χ l (some ⟨_, hZ0 i⟩) + β i * χ l none) / (1 + χ l none) with hlam
  have hHK : LinearMap.ker (T.Lt t (G.y t v + k)).mulVecLin ≤ Ksub G T t v := by
    intro g hg
    obtain ⟨h₀', h₀'H, β', rfl⟩ := (F.mem_ker_iff_block hk hνk hAk hinv g).1 hg
    exact (Ksub G T t v).add_mem h₀'H.1 ((Ksub G T t v).smul_mem _ hk)
  have hBH : ∀ i : ChIdx G T t v k, ∀ h ∈ LinearMap.ker (T.Lt t (G.y t v + k)).mulVecLin,
      i.1.2 h ∈ LinearMap.ker (T.Lt t (G.y t v + k)).mulVecLin := fun i h hh => by
    have := Submodule.add_mem _ (hBKmem i h (hHK hh)) (Submodule.smul_mem _ (β i) hh)
    simpa using this
  -- `B̄ i` commutes with the family
  have hbcomm : ∀ (i : ChIdx G T t v k) (o : Option CF.Zq), Commute ((Ksub G T t v).mapQ (Ksub G T t v) i.1.2 (hBK i)) (f o) := by
    intro i o
    generalize hb : (Ksub G T t v).mapQ (Ksub G T t v) i.1.2 (hBK i) = b
    have hPb' := hPb i
    rw [hb] at hPb'
    generalize hR : CF.opq (h₀H i).1 (hA₀ i) + β i • CF.opq hk hAk = R at hPb'
    generalize hPdef : (1 : Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v)) + CF.opq hk hAk = P at hPb'
    have hP' := hP i
    rw [hPdef] at hP'
    have hPo : Commute P (f o) := by
      rw [← hPdef]; exact (Commute.one_left _).add_left (hcom none o)
    have hRo : Commute R (f o) := by
      rw [← hR]; exact (hcom (some ⟨_, hZ0 i⟩) o).add_left ((hcom none o).smul_left _)
    have h1 : P * (b * f o) = P * (f o * b) := by
      calc P * (b * f o) = (P * b) * f o := (mul_assoc _ _ _).symm
        _ = R * f o := by rw [hPb']
        _ = f o * R := hRo.eq
        _ = f o * (P * b) := by rw [hPb']
        _ = P * (f o * b) := by rw [← mul_assoc, ← hPo.eq, mul_assoc]
    refine LinearMap.ext fun m => hP' ?_
    have := LinearMap.congr_fun h1 m
    rwa [Module.End.mul_apply, Module.End.mul_apply] at this
  refine ⟨n, χ, β, lam, hinj, hex, ⟨h₀, A₀, h₀H, hA₀, hZ0, fun i => ⟨heq i, fun l => rfl⟩⟩, BlockData.of_quotient hHK hBH hBKmem hBK
    (fun l => jsp f (χ l)) ?_ ?_ lam ?_ ?_⟩
  · exact (Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f
      (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcom j i) φ)).comp hinj
  · have htop : ⨆ χ0 : Option CF.Zq → ℂ, jsp f χ0 = ⊤ :=
      Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo f
        (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcom j i) φ)
        (fun i => Module.End.iSup_maxGenEigenspace_eq_top _)
    rw [eq_top_iff, ← htop]
    refine iSup_le fun χ0 => ?_
    by_cases h0 : jsp f χ0 = ⊥
    · rw [h0]; exact bot_le
    · obtain ⟨l, rfl⟩ := hex χ0 h0
      exact le_iSup (fun l => jsp f (χ l)) l
  · intro (i : ChIdx G T t v k) (l : Fin n) m hm
    have hm' : m ∈ jsp f (χ l) := hm
    show _ ∈ jsp f (χ l)
    exact (Submodule.mem_iInf _).2 fun o => Module.End.mapsTo_maxGenEigenspace_of_comm (hbcomm i o).symm _
      ((Submodule.mem_iInf _).1 hm' o)
  · intro (i : ChIdx G T t v k) (l : Fin n)
    obtain ⟨N₀, hN₀⟩ : ∃ N : ℕ, ∀ m ∈ jsp f (χ l), ((f (some ⟨_, hZ0 i⟩) -
        χ l (some ⟨_, hZ0 i⟩) • (1 : Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v))) ^ N) m = 0 := by
      refine ⟨(f (some ⟨_, hZ0 i⟩)).maxGenEigenspaceIndex (χ l (some ⟨_, hZ0 i⟩)), fun m hm => ?_⟩
      have := (Submodule.mem_iInf _).1 hm (some ⟨_, hZ0 i⟩)
      rw [Module.End.maxGenEigenspace_eq] at this
      exact LinearMap.mem_ker.1 (Module.End.mem_genEigenspace_nat.1 this)
    obtain ⟨N₁, hN₁⟩ : ∃ N : ℕ, ∀ m ∈ jsp f (χ l), ((f none -
        χ l none • (1 : Module.End ℂ ((Idx m₁ m₂ m₃ → ℂ) ⧸ Ksub G T t v))) ^ N) m = 0 := by
      refine ⟨(f none).maxGenEigenspaceIndex (χ l none), fun m hm => ?_⟩
      have := (Submodule.mem_iInf _).1 hm none
      rw [Module.End.maxGenEigenspace_eq] at this
      exact LinearMap.mem_ker.1 (Module.End.mem_genEigenspace_nat.1 this)
    refine ⟨N₀ + N₁, fun m hm => ?_⟩
    exact (eigen_of_P (hcom (some ⟨_, hZ0 i⟩) none) (hP i) (hPb i) (hN₀ m hm) (hN₁ m hm)).2

set_option maxHeartbeats 1600000 in
/-- **the pointwise joint spaces at the rescaled point `(e^t, e^{tb}(y + k))`** for a complete family of distinct
functionals (the data (J⁺) at that point): exactly one contains `e^{tb}K`, the others meet it in the pointwise
kernel, and modulo `e^{tb}K` each is the sum of the rescaled joint spaces of `{Ā_k} ∪ Z` whose eigenvalue function
is that functional (`types` applied to `chart_blockDataJ`, transported by `sclE`) -/
theorem ptJoint_typesJ (F : PtFacts G T t v ρ) (CF : ChartTriFacts G T t v ρ vs A)
    {k : Idx m₁ m₂ m₃ → ℂ} (hk : k ∈ G.Kker T t v) (hνk : G.nu t v k ≠ 0)
    {Ak : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)} (hAk : G.Represents T t v ρ k Ak)
    (hinv : ∀ z, z + Ak z ∈ G.Kker T t v → z ∈ G.Kker T t v)
    {τ : Type*} [Fintype τ] (μ : τ → ((Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ))
    (hμ : ∀ s s', (∀ i : PtIdx T (Complex.exp t) (scl T t (G.y t v + k)), μ s i.1.1 = μ s' i.1.1) → s = s')
    (hlt : finrank ℂ (ptKer T (Complex.exp t) (scl T t (G.y t v + k))) <
      finrank ℂ ((Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ))))
    (hsum : ∑ s, finrank ℂ (ptJoint T (Complex.exp t) (scl T t (G.y t v + k)) (μ s)) +
        finrank ℂ (ptKer T (Complex.exp t) (scl T t (G.y t v + k))) =
      finrank ℂ (Idx m₁ m₂ m₃ → ℂ) + Fintype.card τ * finrank ℂ (ptKer T (Complex.exp t) (scl T t (G.y t v + k)))) :
    ∃ (n : ℕ) (χ : Fin n → Option CF.Zq → ℂ) (lam : Fin n → PtIdx T (Complex.exp t) (scl T t (G.y t v + k)) → ℂ),
      Function.Injective χ ∧ (∀ χ0, jsp (famK CF hk hAk) χ0 ≠ ⊥ → ∃ l, χ l = χ0) ∧
      (∃ s, (Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) ≤
        ptJoint T (Complex.exp t) (scl T t (G.y t v + k)) (μ s)) ∧
      (∀ s s', (Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) ≤
          ptJoint T (Complex.exp t) (scl T t (G.y t v + k)) (μ s) →
        (Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) ≤
          ptJoint T (Complex.exp t) (scl T t (G.y t v + k)) (μ s') → s = s') ∧
      (∀ s, (Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) ≤
          ptJoint T (Complex.exp t) (scl T t (G.y t v + k)) (μ s) ∨
        finrank ℂ ↥(ptJoint T (Complex.exp t) (scl T t (G.y t v + k)) (μ s) ⊓
          (Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ))) =
          finrank ℂ (ptKer T (Complex.exp t) (scl T t (G.y t v + k)))) ∧
      ∀ s, ptJoint T (Complex.exp t) (scl T t (G.y t v + k)) (μ s) ⊔
          (Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) =
        (Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) ⊔
          ⨆ l ∈ {l | ∀ i, lam l i = μ s i.1.1},
            ((jsp (famK CF hk hAk) (χ l)).comap (Ksub G T t v).mkQ).map
              (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) := by
  obtain ⟨n, χ, β, lam, hinj, hex, BD⟩ := chart_blockDataJ F CF hk hνk hAk hinv
  have BD' := BD.transport (sclE T t) (ptToCh G T t v k)
    (fun i : PtIdx T (Complex.exp t) (scl T t (G.y t v + k)) => i.1.2) (fun i d => by
      show i.1.2 (scl T t d) = scl T t (scl T (-t) (i.1.2 (scl T t d)))
      rw [scl_scl_neg])
  rw [← ptKer_sclE] at BD'
  have hpos : 1 ≤ Fintype.card (Idx m₁ m₂ m₃) := by
    have := Submodule.finrank_le
      ((Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)))
    rw [Module.finrank_fintype_fun_eq_card] at this
    omega
  obtain ⟨h1, h2, h3, h4⟩ := BD'.types (N := Fintype.card (Idx m₁ m₂ m₃)) hpos
    (fun s i => μ s i.1.1) hμ hlt hsum
  exact ⟨n, χ, _, hinj, hex, h1, h2, h3, h4⟩

set_option maxHeartbeats 1600000 in
/-- `ptJoint_typesJ` and: every nonzero joint space of `{Ā_k} ∪ Z` has the eigenvalue function of one of the
functionals. **the pointwise joint spaces at the rescaled point `(e^t, e^{tb}(y + k))`** for a complete family of distinct
functionals (the data (J⁺) at that point): exactly one contains `e^{tb}K`, the others meet it in the pointwise
kernel, and modulo `e^{tb}K` each is the sum of the rescaled joint spaces of `{Ā_k} ∪ Z` whose eigenvalue function
is that functional (`types` applied to `chart_blockDataJ`, transported by `sclE`) -/
theorem ptJoint_typesJ' (F : PtFacts G T t v ρ) (CF : ChartTriFacts G T t v ρ vs A)
    {k : Idx m₁ m₂ m₃ → ℂ} (hk : k ∈ G.Kker T t v) (hνk : G.nu t v k ≠ 0)
    {Ak : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)} (hAk : G.Represents T t v ρ k Ak)
    (hinv : ∀ z, z + Ak z ∈ G.Kker T t v → z ∈ G.Kker T t v)
    {τ : Type*} [Fintype τ] (μ : τ → ((Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ))
    (hμ : ∀ s s', (∀ i : PtIdx T (Complex.exp t) (scl T t (G.y t v + k)), μ s i.1.1 = μ s' i.1.1) → s = s')
    (hlt : finrank ℂ (ptKer T (Complex.exp t) (scl T t (G.y t v + k))) <
      finrank ℂ ((Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ))))
    (hsum : ∑ s, finrank ℂ (ptJoint T (Complex.exp t) (scl T t (G.y t v + k)) (μ s)) +
        finrank ℂ (ptKer T (Complex.exp t) (scl T t (G.y t v + k))) =
      finrank ℂ (Idx m₁ m₂ m₃ → ℂ) + Fintype.card τ * finrank ℂ (ptKer T (Complex.exp t) (scl T t (G.y t v + k)))) :
    ∃ (n : ℕ) (χ : Fin n → Option CF.Zq → ℂ) (lam : Fin n → PtIdx T (Complex.exp t) (scl T t (G.y t v + k)) → ℂ),
      Function.Injective χ ∧ (∀ χ0, jsp (famK CF hk hAk) χ0 ≠ ⊥ → ∃ l, χ l = χ0) ∧
      (∃ s, (Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) ≤
        ptJoint T (Complex.exp t) (scl T t (G.y t v + k)) (μ s)) ∧
      (∀ s s', (Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) ≤
          ptJoint T (Complex.exp t) (scl T t (G.y t v + k)) (μ s) →
        (Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) ≤
          ptJoint T (Complex.exp t) (scl T t (G.y t v + k)) (μ s') → s = s') ∧
      (∀ s, (Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) ≤
          ptJoint T (Complex.exp t) (scl T t (G.y t v + k)) (μ s) ∨
        finrank ℂ ↥(ptJoint T (Complex.exp t) (scl T t (G.y t v + k)) (μ s) ⊓
          (Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ))) =
          finrank ℂ (ptKer T (Complex.exp t) (scl T t (G.y t v + k)))) ∧
      (∀ s, ptJoint T (Complex.exp t) (scl T t (G.y t v + k)) (μ s) ⊔
          (Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) =
        (Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) ⊔
          ⨆ l ∈ {l | ∀ i, lam l i = μ s i.1.1},
            ((jsp (famK CF hk hAk) (χ l)).comap (Ksub G T t v).mkQ).map
              (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ))) ∧
      ∀ l, jsp (famK CF hk hAk) (χ l) ≠ ⊥ → ∃ s, ∀ i, lam l i = μ s i.1.1 := by
  obtain ⟨n, χ, β, lam, hinj, hex, BD⟩ := chart_blockDataJ F CF hk hνk hAk hinv
  have BD' := BD.transport (sclE T t) (ptToCh G T t v k)
    (fun i : PtIdx T (Complex.exp t) (scl T t (G.y t v + k)) => i.1.2) (fun i d => by
      show i.1.2 (scl T t d) = scl T t (scl T (-t) (i.1.2 (scl T t d)))
      rw [scl_scl_neg])
  rw [← ptKer_sclE] at BD'
  have hpos : 1 ≤ Fintype.card (Idx m₁ m₂ m₃) := by
    have := Submodule.finrank_le
      ((Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)))
    rw [Module.finrank_fintype_fun_eq_card] at this
    omega
  obtain ⟨h1, h2, h3, h4, h5⟩ := BD'.types_cover (N := Fintype.card (Idx m₁ m₂ m₃)) hpos
    (fun s i => μ s i.1.1) hμ hlt hsum
  refine ⟨n, χ, _, hinj, hex, h1, h2, h3, h4, fun l hl => h5 l ?_⟩
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hl
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ m
  intro hbot
  have hmem : sclE T t u ∈ ((jsp (famK CF hk hAk) (χ l)).comap (Ksub G T t v).mkQ).map
      (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) := ⟨u, hm, rfl⟩
  have h0 := Submodule.mem_map_of_mem (f := ((Ksub G T t v).map
    (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ))).mkQ) hmem
  rw [hbot, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  obtain ⟨u', hu', he⟩ := h0
  have : u' = u := (sclE T t).injective he
  subst this
  exact hm0 ((Submodule.Quotient.mk_eq_zero _).2 hu')

set_option maxHeartbeats 1600000 in
/-- `ptJoint_typesJ'` with the eigenvalue formula of `chart_blockDataJF` at the pairs of `PtIdx`. `ptJoint_typesJ` and: every nonzero joint space of `{Ā_k} ∪ Z` has the eigenvalue function of one of the
functionals. **the pointwise joint spaces at the rescaled point `(e^t, e^{tb}(y + k))`** for a complete family of distinct
functionals (the data (J⁺) at that point): exactly one contains `e^{tb}K`, the others meet it in the pointwise
kernel, and modulo `e^{tb}K` each is the sum of the rescaled joint spaces of `{Ā_k} ∪ Z` whose eigenvalue function
is that functional (`types` applied to `chart_blockDataJ`, transported by `sclE`) -/
theorem ptJoint_typesJF (F : PtFacts G T t v ρ) (CF : ChartTriFacts G T t v ρ vs A)
    {k : Idx m₁ m₂ m₃ → ℂ} (hk : k ∈ G.Kker T t v) (hνk : G.nu t v k ≠ 0)
    {Ak : Module.End ℂ (Idx m₁ m₂ m₃ → ℂ)} (hAk : G.Represents T t v ρ k Ak)
    (hinv : ∀ z, z + Ak z ∈ G.Kker T t v → z ∈ G.Kker T t v)
    {τ : Type*} [Fintype τ] (μ : τ → ((Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ))
    (hμ : ∀ s s', (∀ i : PtIdx T (Complex.exp t) (scl T t (G.y t v + k)), μ s i.1.1 = μ s' i.1.1) → s = s')
    (hlt : finrank ℂ (ptKer T (Complex.exp t) (scl T t (G.y t v + k))) <
      finrank ℂ ((Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ))))
    (hsum : ∑ s, finrank ℂ (ptJoint T (Complex.exp t) (scl T t (G.y t v + k)) (μ s)) +
        finrank ℂ (ptKer T (Complex.exp t) (scl T t (G.y t v + k))) =
      finrank ℂ (Idx m₁ m₂ m₃ → ℂ) + Fintype.card τ * finrank ℂ (ptKer T (Complex.exp t) (scl T t (G.y t v + k)))) :
    ∃ (n : ℕ) (χ : Fin n → Option CF.Zq → ℂ) (lam : Fin n → PtIdx T (Complex.exp t) (scl T t (G.y t v + k)) → ℂ),
      Function.Injective χ ∧ (∀ χ0, jsp (famK CF hk hAk) χ0 ≠ ⊥ → ∃ l, χ l = χ0) ∧
      (∃ (h₀ : PtIdx T (Complex.exp t) (scl T t (G.y t v + k)) → Idx m₁ m₂ m₃ → ℂ)
        (A₀ : PtIdx T (Complex.exp t) (scl T t (G.y t v + k)) → Module.End ℂ (Idx m₁ m₂ m₃ → ℂ))
        (β : PtIdx T (Complex.exp t) (scl T t (G.y t v + k)) → ℂ)
        (hh : ∀ i, h₀ i ∈ G.H0 T t v) (hA : ∀ i, G.Represents T t v ρ (h₀ i) (A₀ i))
        (hZ : ∀ i, CF.opq (hh i).1 (hA i) ∈ CF.Zq),
        ∀ i, scl T (-t) i.1.1 = h₀ i + β i • k ∧
          ∀ l, lam l i = (χ l (some ⟨_, hZ i⟩) + β i * χ l none) / (1 + χ l none)) ∧
      (∃ s, (Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) ≤
        ptJoint T (Complex.exp t) (scl T t (G.y t v + k)) (μ s)) ∧
      (∀ s s', (Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) ≤
          ptJoint T (Complex.exp t) (scl T t (G.y t v + k)) (μ s) →
        (Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) ≤
          ptJoint T (Complex.exp t) (scl T t (G.y t v + k)) (μ s') → s = s') ∧
      (∀ s, (Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) ≤
          ptJoint T (Complex.exp t) (scl T t (G.y t v + k)) (μ s) ∨
        finrank ℂ ↥(ptJoint T (Complex.exp t) (scl T t (G.y t v + k)) (μ s) ⊓
          (Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ))) =
          finrank ℂ (ptKer T (Complex.exp t) (scl T t (G.y t v + k)))) ∧
      (∀ s, ptJoint T (Complex.exp t) (scl T t (G.y t v + k)) (μ s) ⊔
          (Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) =
        (Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) ⊔
          ⨆ l ∈ {l | ∀ i, lam l i = μ s i.1.1},
            ((jsp (famK CF hk hAk) (χ l)).comap (Ksub G T t v).mkQ).map
              (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ))) ∧
      ∀ l, jsp (famK CF hk hAk) (χ l) ≠ ⊥ → ∃ s, ∀ i, lam l i = μ s i.1.1 := by
  obtain ⟨n, χ, β, lam, hinj, hex, ⟨h₀, A₀, hh, hA, hZ, hform⟩, BD⟩ := chart_blockDataJF F CF hk hνk hAk hinv
  have BD' := BD.transport (sclE T t) (ptToCh G T t v k)
    (fun i : PtIdx T (Complex.exp t) (scl T t (G.y t v + k)) => i.1.2) (fun i d => by
      show i.1.2 (scl T t d) = scl T t (scl T (-t) (i.1.2 (scl T t d)))
      rw [scl_scl_neg])
  rw [← ptKer_sclE] at BD'
  have hpos : 1 ≤ Fintype.card (Idx m₁ m₂ m₃) := by
    have := Submodule.finrank_le
      ((Ksub G T t v).map (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)))
    rw [Module.finrank_fintype_fun_eq_card] at this
    omega
  obtain ⟨h1, h2, h3, h4, h5⟩ := BD'.types_cover (N := Fintype.card (Idx m₁ m₂ m₃)) hpos
    (fun s i => μ s i.1.1) hμ hlt hsum
  refine ⟨n, χ, _, hinj, hex, ⟨fun i => h₀ (ptToCh G T t v k i), fun i => A₀ (ptToCh G T t v k i),
    fun i => β (ptToCh G T t v k i), fun i => hh _, fun i => hA _, fun i => hZ _,
    fun i => ⟨(hform (ptToCh G T t v k i)).1, fun l => (hform (ptToCh G T t v k i)).2 l⟩⟩,
    h1, h2, h3, h4, fun l hl => h5 l ?_⟩
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hl
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ m
  intro hbot
  have hmem : sclE T t u ∈ ((jsp (famK CF hk hAk) (χ l)).comap (Ksub G T t v).mkQ).map
      (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) := ⟨u, hm, rfl⟩
  have h0 := Submodule.mem_map_of_mem (f := ((Ksub G T t v).map
    (sclE T t : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ))).mkQ) hmem
  rw [hbot, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  obtain ⟨u', hu', he⟩ := h0
  have : u' = u := (sclE T t).injective he
  subst this
  exact hm0 ((Submodule.Quotient.mk_eq_zero _).2 hu')

end S45

end Circle
