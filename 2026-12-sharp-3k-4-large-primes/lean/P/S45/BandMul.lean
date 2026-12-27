import P.S45.PoleTNSat

/-!
# S45/BandMul — sections vanishing on the band (for the assembly of `PolarPairVal0TN`)

`mulT z c` multiplies the section `c` (digit expansion `Σ_u c_{a,u} T^u` on each arc) by `T − z`:
`(mulT z c)_{a,u} = c_{a,u−1} − z c_{a,u}`. On `GammaSet` at twist `k ≥ 1` it lands in `GammaSet` at twist `k − 1`
(digits are intervals; the relations between the values `yAt` are homogeneous and every value is multiplied by
`ζ^s − z`), its field is `(T − z)·fieldX c`, so it stays a kernel field, and its band sums are multiplied by
`ζ^n − z`. Iterating over `z = ζ^n`, `n` in the band, gives a section vanishing on the band whose list sums at the
points of `𝒮` are those of `c` times nonzero constants. Source: w2-a7.tex l.651 ("a generic global section of `ℱ`
vanishing on the band", the band being `L` points and the twist of `ℱ` growing linearly in `Q`).

Main results: **`mulT_gamma`**, **`yAt_mulT`**, **`fieldX_mulT`**, **`bandSum_mulT`**, and their iterates.
-/

open MvPolynomial Finset

noncomputable section

namespace Circle

namespace S45

namespace Sep

variable {m₁ m₂ m₃ : ℕ}

local notation "Rp" => MvPolynomial (Idx m₁ m₂ m₃) ℂ

/-- shifting a sum along a character: `Σ_{u∈D} F(u−1) E(u) = e Σ_{u∈D} F(u) E(u)` when `F` is supported on
`{u ∈ D : u + 1 ∈ D}` -/
theorem shift_sum {R : Type*} [CommRing R] (D : Finset ℤ) (F E : ℤ → R) (e : R) (hE : ∀ u, E u = e * E (u - 1))
    (hF : ∀ u, F u ≠ 0 → u ∈ D ∧ u + 1 ∈ D) :
    ∑ u ∈ D, F (u - 1) * E u = e * ∑ u ∈ D, F u * E u := by
  classical
  set G : ℤ → R := fun u => F u * E u
  have h1 : ∑ u ∈ D, F (u - 1) * E u = e * ∑ u ∈ D, G (u - 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by simp only [G]; rw [hE u]; ring
  rw [h1]
  congr 1
  set S := D.filter (fun u => u + 1 ∈ D)
  have hG : ∀ u, G u ≠ 0 → u ∈ S := fun u hu => by
    have hFu : F u ≠ 0 := fun h => hu (by simp only [G, h, zero_mul])
    obtain ⟨h1, h2⟩ := hF u hFu
    exact Finset.mem_filter.2 ⟨h1, h2⟩
  have e1 : ∑ u ∈ D, G (u - 1) = ∑ v ∈ D.map (Equiv.subRight (1 : ℤ)).toEmbedding, G v := by
    rw [Finset.sum_map]; rfl
  have e2 : ∑ v ∈ D.map (Equiv.subRight (1 : ℤ)).toEmbedding, G v = ∑ v ∈ S, G v := by
    refine (Finset.sum_subset (fun v hv => ?_) fun v _ hv => ?_).symm
    · obtain ⟨-, h2⟩ := Finset.mem_filter.1 hv
      exact Finset.mem_map.2 ⟨v + 1, h2, by simp⟩
    · by_contra h; exact hv (hG v h)
  have e3 : ∑ v ∈ D, G v = ∑ v ∈ S, G v := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv => ?_).symm
    by_contra h; exact hv (hG v h)
  rw [e1, e2, e3]

/-- digits are intervals -/
theorem digits_convex (T : Trio m₁ m₂ m₃) (Q : ℕ) (cl : Fin 3 → Bool) (a : Idx m₁ m₂ m₃) {x y u : ℤ}
    (hx : x ∈ T.digitsOfArc Q cl a) (hy : y ∈ T.digitsOfArc Q cl a) (h1 : x ≤ u) (h2 : u ≤ y) :
    u ∈ T.digitsOfArc Q cl a := by
  unfold Trio.digitsOfArc at *
  split_ifs at * <;> simp only [Finset.mem_Icc, Finset.mem_Ioo] at * <;> omega

/-- multiplication of a section by `T − z` -/
def mulT (z : ℂ) (c : Idx m₁ m₂ m₃ → ℤ → Rp) : Idx m₁ m₂ m₃ → ℤ → Rp :=
  fun a u => c a (u - 1) - C z * c a u

theorem support_of_gamma {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {Q : ℕ} {cl : Fin 3 → Bool}
    {L dF k : ℕ} (hk : 1 ≤ k) {c : Idx m₁ m₂ m₃ → ℤ → Rp} (hc : c ∈ T.GammaSet Rsp Q cl L dF k) (a : Idx m₁ m₂ m₃) :
    ∀ u, c a u ≠ 0 → u ∈ T.digitsOfArc Q cl a ∧ u + 1 ∈ T.digitsOfArc Q cl a := by
  intro u hu
  obtain ⟨hD, u', hu', hle⟩ := hc.1 a u hu
  exact ⟨hD, digits_convex T Q cl a hD hu' (by omega) (by omega)⟩

/-- the per-arc sums are multiplied by `w − z` -/
theorem arcSum_mulT {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {Q : ℕ} {cl : Fin 3 → Bool}
    {L dF k : ℕ} (hk : 1 ≤ k) {c : Idx m₁ m₂ m₃ → ℤ → Rp} (hc : c ∈ T.GammaSet Rsp Q cl L dF k) (z : ℂ)
    {w : ℂ} (hw : w ≠ 0) (a : Idx m₁ m₂ m₃) :
    ∑ u ∈ T.digitsOfArc Q cl a, mulT z c a u * C (w ^ u) =
      C (w - z) * ∑ u ∈ T.digitsOfArc Q cl a, c a u * C (w ^ u) := by
  have hs := shift_sum (T.digitsOfArc Q cl a) (fun u => c a u) (fun u => C (w ^ u)) (C w)
    (fun u => by rw [← C_mul, ← zpow_one_add₀ hw]; congr 2; ring) (support_of_gamma hk hc a)
  simp only [mulT, sub_mul, Finset.sum_sub_distrib, hs, map_sub, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun u _ => by ring

theorem yAt_mulT {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {cl : Fin 3 → Bool}
    {L dF k : ℕ} (hk : 1 ≤ k) {c : Idx m₁ m₂ m₃ → ℤ → Rp} (hc : c ∈ T.GammaSet Rsp Q cl L dF k) (z : ℂ)
    (s : ℕ) (l : Fin 3) :
    T.yAt Q cl (mulT z c) s l = C (zeta Q ^ (s : ℤ) - z) * T.yAt Q cl c s l := by
  simp only [Trio.yAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [arcSum_mulT hk hc z (zpow_ne_zero _ zeta_ne) a, Finset.mul_sum]

theorem multiHomog_sub_smul {f g : Rp} {deg : Fin 3 → ℕ} (hf : MultiHomog f deg) (hg : MultiHomog g deg) (z : ℂ) :
    MultiHomog (f - C z * g) deg := by
  intro e he l
  have he' := MvPolynomial.support_sub _ f (C z * g) he
  rcases Finset.mem_union.1 he' with h | h
  · exact hf e h l
  · rw [C_mul'] at h; exact hg e (MvPolynomial.support_smul h) l

/-- **`mulT` on sections** -/
theorem mulT_gamma {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {cl : Fin 3 → Bool}
    {L dF k : ℕ} (hk : 1 ≤ k) {c : Idx m₁ m₂ m₃ → ℤ → Rp} (hc : c ∈ T.GammaSet Rsp Q cl L dF k) (z : ℂ) :
    mulT z c ∈ T.GammaSet Rsp Q cl L dF (k - 1) := by
  refine ⟨fun a u hu => ?_, fun a u => multiHomog_sub_smul (hc.2.1 a (u - 1)) (hc.2.1 a u) z,
    fun s hs l l' => ?_, fun s hs l l' => ?_⟩
  · by_cases h1 : c a (u - 1) = 0
    · have h2 : c a u ≠ 0 := fun h2 => hu (by simp only [mulT, h1, h2, mul_zero, sub_zero])
      obtain ⟨hD, u', hu', hle⟩ := hc.1 a u h2
      exact ⟨hD, u', hu', by omega⟩
    · obtain ⟨hD, u', hu', hle⟩ := hc.1 a (u - 1) h1
      exact ⟨digits_convex T Q cl a hD hu' (by omega) (by omega), u', hu', by omega⟩
  · rw [yAt_mulT hk hc, yAt_mulT hk hc]
    have := hc.2.2.1 s hs l l'
    linear_combination C (zeta Q ^ (s : ℤ) - z) * this
  · rw [yAt_mulT hk hc, yAt_mulT hk hc]
    have := hc.2.2.2 s hs l l'
    linear_combination C (zeta Q ^ (s : ℤ) - z) * this

/-- the field of `mulT z c` is `(T − z)·fieldX c` -/
theorem fieldX_mulT {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {Q : ℕ} {cl : Fin 3 → Bool}
    {L dF k : ℕ} (hk : 1 ≤ k) {c : Idx m₁ m₂ m₃ → ℤ → Rp} (hc : c ∈ T.GammaSet Rsp Q cl L dF k) (z : ℂ) :
    T.fieldX Q cl (mulT z c) = (Trio.varT - algebraMap ℂ (Trio.KT m₁ m₂ m₃) z) • T.fieldX Q cl c := by
  funext a
  have hs := shift_sum (T.digitsOfArc Q cl a) (fun u => aeval (T.pOfX Q cl) (c a u))
    (fun u => (Trio.varT : Trio.KT m₁ m₂ m₃) ^ u) Trio.varT
    (fun u => by rw [← zpow_one_add₀ varT_ne]; congr 1; ring)
    (fun u hu => support_of_gamma hk hc a u fun h => hu (by rw [h, map_zero]))
  simp only [Trio.fieldX, mulT, map_sub, map_mul, aeval_C, sub_mul, Finset.sum_sub_distrib, Pi.smul_apply,
    smul_eq_mul]
  rw [hs, Finset.mul_sum (s := T.digitsOfArc Q cl a) (a := algebraMap ℂ _ z)]
  congr 1
  exact Finset.sum_congr rfl fun u _ => by ring

/-! ## iterates -/

/-- multiplication by `∏_{z ∈ zs} (T − z)` -/
def mulL : List ℂ → (Idx m₁ m₂ m₃ → ℤ → Rp) → Idx m₁ m₂ m₃ → ℤ → Rp
  | [], c => c
  | z :: zs, c => mulT z (mulL zs c)

theorem mulL_gamma {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {cl : Fin 3 → Bool}
    {L dF k : ℕ} (zs : List ℂ) (hk : zs.length ≤ k) {c : Idx m₁ m₂ m₃ → ℤ → Rp}
    (hc : c ∈ T.GammaSet Rsp Q cl L dF k) : mulL zs c ∈ T.GammaSet Rsp Q cl L dF (k - zs.length) := by
  induction zs with
  | nil => simpa [mulL] using hc
  | cons z zs ih =>
    have h := mulT_gamma (k := k - zs.length) (by simp at hk; omega) (ih (by simp at hk; omega)) z
    simpa [mulL, Nat.sub_sub, add_comm] using h

theorem arcSum_mulL {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {cl : Fin 3 → Bool}
    {L dF k : ℕ} (zs : List ℂ) (hk : zs.length ≤ k) {c : Idx m₁ m₂ m₃ → ℤ → Rp}
    (hc : c ∈ T.GammaSet Rsp Q cl L dF k) {w : ℂ} (hw : w ≠ 0) (a : Idx m₁ m₂ m₃) :
    ∑ u ∈ T.digitsOfArc Q cl a, mulL zs c a u * C (w ^ u) =
      C (zs.map (fun z => w - z)).prod * ∑ u ∈ T.digitsOfArc Q cl a, c a u * C (w ^ u) := by
  induction zs with
  | nil => simp [mulL]
  | cons z zs ih =>
    have hk' : zs.length ≤ k := by simp at hk; omega
    have hg := mulL_gamma zs hk' hc
    rw [show mulL (z :: zs) c = mulT z (mulL zs c) from rfl,
      arcSum_mulT (k := k - zs.length) (by simp at hk; omega) hg z hw a, ih hk']
    simp only [List.map_cons, List.prod_cons, map_mul]; ring

theorem yAt_mulL {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {cl : Fin 3 → Bool}
    {L dF k : ℕ} (zs : List ℂ) (hk : zs.length ≤ k) {c : Idx m₁ m₂ m₃ → ℤ → Rp}
    (hc : c ∈ T.GammaSet Rsp Q cl L dF k) (s : ℕ) (l : Fin 3) :
    T.yAt Q cl (mulL zs c) s l = C (zs.map (fun z => zeta Q ^ (s : ℤ) - z)).prod * T.yAt Q cl c s l := by
  simp only [Trio.yAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [arcSum_mulL zs hk hc (zpow_ne_zero _ zeta_ne) a, Finset.mul_sum]

theorem fieldX_mulL {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {Q : ℕ} [NeZero Q] {cl : Fin 3 → Bool}
    {L dF k : ℕ} (zs : List ℂ) (hk : zs.length ≤ k) {c : Idx m₁ m₂ m₃ → ℤ → Rp}
    (hc : c ∈ T.GammaSet Rsp Q cl L dF k) :
    T.fieldX Q cl (mulL zs c) =
      (zs.map (fun z => Trio.varT - algebraMap ℂ (Trio.KT m₁ m₂ m₃) z)).prod • T.fieldX Q cl c := by
  induction zs with
  | nil => simp [mulL]
  | cons z zs ih =>
    have hk' : zs.length ≤ k := by simp at hk; omega
    rw [show mulL (z :: zs) c = mulT z (mulL zs c) from rfl,
      fieldX_mulT (k := k - zs.length) (by simp at hk; omega) (mulL_gamma zs hk' hc) z, ih hk', smul_smul]
    simp only [List.map_cons, List.prod_cons]

end Sep

end S45

end Circle
