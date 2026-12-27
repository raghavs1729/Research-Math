import P.S45.FocalAbstract
import P.Circle.Chart
import P.Linalg.TensorFacts

/-!
# S45/FocalChart — B4.1 (1), (3) at a chart point

`focalLie_of` is the conclusion of `focalLie` from the conclusions of `normalMaps`
(B3.5 (i), (v), (vi)) and `hessianIdentities` (B3.7 (2) and the commutation part of (3)) at the point.
No presentation theorem (Gabber–Kac / Chevalley–Serre) is used.
-/

open Matrix Module

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ)
  (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ)

theorem projL_add (i : Fin 3) (z w : Idx m₁ m₂ m₃ → ℂ) :
    FocalChart.projL i (z + w) = FocalChart.projL i z + FocalChart.projL i w := by
  funext a
  simp only [FocalChart.projL, Pi.add_apply, map_add]
  split_ifs <;> ring

theorem projL_smul (i : Fin 3) (c : ℂ) (z : Idx m₁ m₂ m₃ → ℂ) :
    FocalChart.projL i (c • z) = c • FocalChart.projL i z := by
  funext a
  simp only [FocalChart.projL, Pi.smul_apply, map_smul, smul_eq_mul]
  split_ifs <;> ring

/-- `ν` as a linear map -/
def nuL : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun := G.nu t v
  map_add' z w := by
    funext i; simp only [FocalChart.nu, Pi.add_apply, map_add, projL_add]; ring
  map_smul' c z := by
    funext i
    simp only [FocalChart.nu, Pi.smul_apply, map_smul, projL_smul, smul_eq_mul, RingHom.id_apply]
    ring

theorem nuL_apply (z : Idx m₁ m₂ m₃ → ℂ) : nuL G t v z = G.nu t v z := rfl

theorem tau3_eq (a b c : Idx m₁ m₂ m₃ → ℂ) :
    tau3 T t a b c = b ⬝ᵥ contract (T.tauExp t) a *ᵥ c := by
  rw [tau3]
  simp only [dotProduct, mulVec, contract, Finset.mul_sum, Finset.sum_mul]
  rw [eq_comm, Finset.sum_comm_cycle]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by ring

theorem tau3_swap (a b c : Idx m₁ m₂ m₃ → ℂ) : tau3 T t a b c = -tau3 T t a c b := by
  rw [tau3_eq, tau3_eq, dotProduct_mulVec b, ← mulVec_transpose, Trio.tauExp, contract_transpose,
    neg_mulVec, neg_dotProduct, dotProduct_comm]

theorem ωth_skew (z p : Idx m₁ m₂ m₃ → ℂ) : G.ωth T t v ρ z p = -G.ωth T t v ρ p z := by
  simp only [FocalChart.ωth, FocalChart.theta, FocalChart.det3, det_fin_three, of_apply]
  rw [tau3_swap]
  simp
  ring

theorem ωth_add (z z' p : Idx m₁ m₂ m₃ → ℂ) :
    G.ωth T t v ρ (z + z') p = G.ωth T t v ρ z p + G.ωth T t v ρ z' p := by
  simp only [FocalChart.ωth, FocalChart.theta, FocalChart.det3, det_fin_three, of_apply, tau3_eq,
    add_dotProduct, ← nuL_apply, map_add]
  simp
  ring

theorem ωth_smul (c : ℂ) (z p : Idx m₁ m₂ m₃ → ℂ) :
    G.ωth T t v ρ (c • z) p = c * G.ωth T t v ρ z p := by
  simp only [FocalChart.ωth, FocalChart.theta, FocalChart.det3, det_fin_three, of_apply, tau3_eq,
    smul_dotProduct, ← nuL_apply, map_smul]
  simp
  ring

/-- `ω` as a bilinear map -/
def ωL : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (G.ωth T t v ρ) (ωth_add G T t v ρ) (ωth_smul G T t v ρ)
    (fun z p p' => by
      rw [ωth_skew, ωth_add, ωth_skew _ _ _ _ _ z p, ωth_skew _ _ _ _ _ z p']; ring)
    (fun c z p => by rw [ωth_skew, ωth_smul, ωth_skew _ _ _ _ _ z p, smul_eq_mul]; ring)

theorem ωL_apply (z p : Idx m₁ m₂ m₃ → ℂ) : ωL G T t v ρ z p = G.ωth T t v ρ z p := rfl

/-- the part of a vector on list `i` -/
def part (i : Fin 3) (z : Idx m₁ m₂ m₃ → ℂ) : Idx m₁ m₂ m₃ → ℂ := fun a =>
  if listOf a = i then z a else 0

theorem part_mem (i : Fin 3) (z : Idx m₁ m₂ m₃ → ℂ) : part i z ∈ (onList i : Submodule ℂ _) :=
  fun a ha => by simp [part, ha]

theorem sum_part (z : Idx m₁ m₂ m₃ → ℂ) : ∑ i, part i z = z := by
  funext a; simp [part, Finset.sum_apply]

theorem listSum_of_mem {i l : Fin 3} (hil : i ≠ l) {z : Idx m₁ m₂ m₃ → ℂ}
    (hz : z ∈ (onList i : Submodule ℂ _)) : listSum l z = 0 := by
  show ∑ a ∈ Finset.univ.filter (fun a => listOf a = l), z a = 0
  refine Finset.sum_eq_zero fun a ha => hz a ?_
  rw [(Finset.mem_filter.1 ha).2]; exact hil.symm

theorem projL_of_mem {i l : Fin 3} (hil : i ≠ l) {z : Idx m₁ m₂ m₃ → ℂ}
    (hz : z ∈ (onList i : Submodule ℂ _)) : FocalChart.projL l z = 0 := by
  funext a
  rw [FocalChart.projL, listSum_of_mem hil hz]
  split_ifs with h
  · rw [hz a (by rw [h]; exact hil.symm)]; simp
  · rfl

theorem nu_part_same (i : Fin 3) (z : Idx m₁ m₂ m₃ → ℂ) :
    G.nu t v (part i z) i = G.nu t v z i := by
  have h1 : listSum i (part i z) = listSum i z := by
    show ∑ a ∈ Finset.univ.filter (fun a => listOf a = i), part i z a =
      ∑ a ∈ Finset.univ.filter (fun a => listOf a = i), z a
    exact Finset.sum_congr rfl fun a ha => by simp [part, (Finset.mem_filter.1 ha).2]
  have h2 : FocalChart.projL i (part i z) = FocalChart.projL i z := by
    funext a
    simp only [FocalChart.projL, h1]
    split_ifs with h
    · simp [part, h]
    · rfl
  simp only [FocalChart.nu, h1, h2]

theorem nu_of_mem {i l : Fin 3} (hil : i ≠ l) {z : Idx m₁ m₂ m₃ → ℂ}
    (hz : z ∈ (onList i : Submodule ℂ _)) : G.nu t v z l = 0 := by
  simp only [FocalChart.nu, listSum_of_mem hil hz, projL_of_mem hil hz, map_zero, mul_zero, add_zero]

/-- **B4.1 (1), (3)** at a chart point -/
theorem focalLie_of
    -- B3.5 (i), (v), (vi)
    (hν : ∀ c : Fin 3 → ℂ, ∃ h ∈ G.Kker T t v, G.nu t v h = c)
    (hrad : ∀ z, (∀ p, G.ωth T t v ρ z p = 0) ↔ z ∈ G.Kker T t v)
    (hsa : ∀ h ∈ G.Kker T t v, ∀ A, G.Represents T t v ρ h A →
      ∀ z p, G.ωth T t v ρ (A z) p = G.ωth T t v ρ z (A p))
    -- B3.7 (2)
    (h2 : ∀ h ∈ G.Kker T t v, ∀ l ∈ G.Kker T t v, ∀ Ah Al,
      G.Represents T t v ρ h Ah → G.Represents T t v ρ l Al →
      ∀ z ∈ G.Ttan t v, ∀ p ∈ G.Ttan t v, G.ωth T t v ρ (Ah (Al z) - Al (Ah z)) p =
        FocalChart.det3 (G.nu t v h) (G.nu t v l) (fun i => G.Theta t v ρ i z p))
    (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ) (hvs : ∀ j, vs j ∈ G.Kker T t v)
    (hνvs : ∀ j, G.nu t v (vs j) = Pi.single j 1)
    (A : Fin 3 → (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ))
    (hA : ∀ j, G.Represents T t v ρ (vs j) (A j))
    -- B3.7 (3), commutation part
    (h3 : ∀ i j k : Fin 3, j = i + 1 → k = i + 2 →
      let Bi := A j ∘ₗ A k - A k ∘ₗ A j
      (∀ z p, G.ωth T t v ρ ((A j ∘ₗ Bi - Bi ∘ₗ A j) z) p = 0) ∧
      (∀ z p, G.ωth T t v ρ ((A k ∘ₗ Bi - Bi ∘ₗ A k) z) p = 0)) :
    let ω := G.ωth T t v ρ
    let Bop : Fin 3 → (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ) := fun i =>
      A (i + 1) ∘ₗ A (i + 2) - A (i + 2) ∘ₗ A (i + 1)
    let Tt := G.Ttan t v
    (∀ i, ∀ z ∈ Tt, ∀ p ∈ Tt, ω (Bop i z) p = -ω z (Bop i p)) ∧
    (∀ i, ∀ z ∈ Tt, z ∈ onList i → ∀ p ∈ Tt,
      ω (Bop (i + 1) z) p = 0 ∧ ω (Bop (i + 2) z) p = 0) ∧
    (∀ z : Fin 3 → Idx m₁ m₂ m₃ → ℂ, (∀ i, z i ∈ Tt) →
      (∀ p ∈ Tt, ω (∑ i, Bop i (z i)) p = 0) → ∀ i, ∀ p ∈ Tt, ω (Bop i (z i)) p = 0) ∧
    (∀ i j, i ≠ j → ∀ z ∈ Tt, ∀ p ∈ Tt,
      ω (Bop j (Bop i (Bop i z))) p = 0 ∧ ω (Bop i (Bop i (Bop j z))) p = 0 ∧
      ω (Bop i (Bop j (Bop i z))) p = 0) := by
  intro ω Bop Tt
  let S : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ) := LinearMap.ker (nuL G t v)
  have hS : ∀ z, z ∈ S ↔ z ∈ Tt := fun z => Iff.rfl
  let L : Fin 3 → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ) := fun i => onList i ⊓ S
  have hsk : ∀ u w, ωL G T t v ρ u w = -ωL G T t v ρ w u := fun u w => ωth_skew G T t v ρ u w
  have hsa' : ∀ i z p, ωL G T t v ρ (A i z) p = ωL G T t v ρ z (A i p) := fun i z p =>
    hsa _ (hvs i) _ (hA i) z p
  have hL : ∀ i, L i ≤ S := fun i => inf_le_right
  have hLs : ∀ z ∈ S, ∃ p : Fin 3 → Idx m₁ m₂ m₃ → ℂ, (∀ i, p i ∈ L i) ∧ z = ∑ i, p i := by
    intro z hz
    refine ⟨fun i => part i z, fun i => ⟨part_mem i z, ?_⟩, (sum_part z).symm⟩
    show G.nu t v (part i z) = 0
    funext l
    by_cases hil : i = l
    · subst hil; rw [nu_part_same]; exact congrFun hz i
    · exact nu_of_mem G t v hil (part_mem i z)
  have hBL : ∀ i, ∀ z ∈ L i, ∀ p ∈ S, ωL G T t v ρ (brk A (i + 1) z) p = 0 ∧
      ωL G T t v ρ (brk A (i + 2) z) p = 0 := by
    intro i z hz p hp
    have hΘ : ∀ l, i ≠ l → G.Theta t v ρ l z p = 0 := fun l hil => by
      rw [FocalChart.Theta, projL_of_mem hil hz.1, map_zero]; simp
    have key : ∀ j k : Fin 3, G.ωth T t v ρ (A j (A k z) - A k (A j z)) p =
        FocalChart.det3 (Pi.single j 1) (Pi.single k 1) (fun i => G.Theta t v ρ i z p) := by
      intro j k
      rw [h2 _ (hvs j) _ (hvs k) _ _ (hA j) (hA k) z hz.2 p hp, hνvs, hνvs]
    refine ⟨(key (i + 1 + 1) (i + 1 + 2)).trans ?_, (key (i + 2 + 1) (i + 2 + 2)).trans ?_⟩
    all_goals
      have h0 := hΘ 0; have h1 := hΘ 1; have h2 := hΘ 2
      fin_cases i <;> simp [FocalChart.det3, det_fin_three] at h0 h1 h2 ⊢ <;> assumption
  have hTK : ∀ z, ∃ z' ∈ S, ∀ p, ωL G T t v ρ (z - z') p = 0 := by
    intro z
    obtain ⟨h, hh, hh'⟩ := hν (G.nu t v z)
    refine ⟨z - h, ?_, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, nuL_apply, nuL_apply, hh', sub_self]
    · rw [sub_sub_cancel]; exact (hrad h).2 hh
  refine ⟨fun i z _ p _ => brk_adj (ωL G T t v ρ) A hsa' i z p,
    fun i z hz hzi p hp => hBL i z ⟨hzi, hz⟩ p hp,
    fun z hz h i p hp => brk_indep (ωL G T t v ρ) hsk A hsa' S L hL hLs hBL z hz h i p hp,
    fun i j hij z _ p _ => brk_words (ωL G T t v ρ) hsk A hsa' S L hL hLs hBL hTK
      (fun i => (h3 i _ _ rfl rfl).1) (fun i => (h3 i _ _ rfl rfl).2) i j hij z p⟩

end S45

end Circle
