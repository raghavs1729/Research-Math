import P.S45.ActiveLeaves

/-!
# S45/DistChart — the record `Distinguished` from the chart of the distinguished eigenform

LEDGER row B4.3d. Source: `w2-a7.tex`, `lem:w2-leaves`, `lem:w2-log`, `lem:w2-dual` (paper on
), with `eq:w2-detrho` and `prop:w2-planes` of `w2-a6.tex`.

Here only the derivative calculus at the generic point: `dvec g p` is the derivative of the vector `p` in
direction `g`, and `T3_dDir` differentiates `τ_z(p, h, l)` (the entries of `τ_z` are powers of `z`, killed
by every `∂/∂x_a`).
-/

open Matrix Module CommutingOps

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}

/-- the derivation `d_g = Σ_b g_b ∂_b` -/
def dgD (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃))
    (g : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) : Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃) :=
  ∑ b, g b • Dx b

theorem dgD_apply (g : Idx m₁ m₂ m₃ → 𝕂) (c : 𝕂) : dgD Dx g c = dDir Dx g c := by
  classical
  have : ∀ (s : Finset (Idx m₁ m₂ m₃)), (∑ b ∈ s, g b • Dx b) c = ∑ b ∈ s, g b * Dx b c := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
        Derivation.smul_apply, smul_eq_mul]
  exact this _

/-- the derivative of a vector in direction `g` -/
def dvec (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃))
    (g p : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) : Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃ :=
  fun a => dDir Dx g (p a)

theorem dDir_add (g : Idx m₁ m₂ m₃ → 𝕂) (c c' : 𝕂) :
    dDir Dx g (c + c') = dDir Dx g c + dDir Dx g c' := by
  rw [← dgD_apply, ← dgD_apply, ← dgD_apply, map_add]

theorem dDir_mul (g : Idx m₁ m₂ m₃ → 𝕂) (c c' : 𝕂) :
    dDir Dx g (c * c') = dDir Dx g c * c' + c * dDir Dx g c' := by
  rw [← dgD_apply, ← dgD_apply, ← dgD_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem dDir_sum {ι : Type*} (s : Finset ι) (g : Idx m₁ m₂ m₃ → 𝕂) (c : ι → 𝕂) :
    dDir Dx g (∑ i ∈ s, c i) = ∑ i ∈ s, dDir Dx g (c i) := by
  rw [← dgD_apply, map_sum]; simp only [dgD_apply]

theorem dDir_zero (g : Idx m₁ m₂ m₃ → 𝕂) : dDir Dx g 0 = 0 := by
  rw [← dgD_apply, map_zero]

theorem dDir_one (g : Idx m₁ m₂ m₃ → 𝕂) : dDir Dx g 1 = 0 := by
  rw [← dgD_apply, Derivation.map_one_eq_zero]

theorem dDir_neg (g : Idx m₁ m₂ m₃ → 𝕂) (c : 𝕂) : dDir Dx g (-c) = -dDir Dx g c := by
  rw [← dgD_apply, ← dgD_apply, map_neg]

theorem dDir_sub (g : Idx m₁ m₂ m₃ → 𝕂) (c c' : 𝕂) :
    dDir Dx g (c - c') = dDir Dx g c - dDir Dx g c' := by
  rw [← dgD_apply, ← dgD_apply, ← dgD_apply, map_sub]

theorem dDir_div (g : Idx m₁ m₂ m₃ → 𝕂) (c c' : 𝕂) (h : c' ≠ 0) :
    dDir Dx g (c / c') = (dDir Dx g c * c' - c * dDir Dx g c') / c' ^ 2 := by
  rw [← dgD_apply, ← dgD_apply, ← dgD_apply, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

/-- `dDir` is linear in the direction -/
theorem dDir_add_dir (g g' : Idx m₁ m₂ m₃ → 𝕂) (c : 𝕂) :
    dDir Dx (g + g') c = dDir Dx g c + dDir Dx g' c := by
  simp only [dDir, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dDir_smul_dir (r : 𝕂) (g : Idx m₁ m₂ m₃ → 𝕂) (c : 𝕂) :
    dDir Dx (r • g) c = r * dDir Dx g c := by
  simp only [dDir, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem dDir_zero_dir (c : 𝕂) : dDir Dx (0 : Idx m₁ m₂ m₃ → 𝕂) c = 0 := by
  simp [dDir]

/-- the directions killing `c` form a subspace -/
def killSp (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (c : Kbar m₁ m₂ m₃) :
    Submodule (Kbar m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) where
  carrier := {g | dDir Dx g c = 0}
  zero_mem' := dDir_zero_dir c
  add_mem' := fun {g g'} hg hg' => by
    show dDir Dx (g + g') c = 0
    rw [dDir_add_dir, show dDir Dx g c = 0 from hg, show dDir Dx g' c = 0 from hg', add_zero]
  smul_mem' := fun r g hg => by
    show dDir Dx (r • g) c = 0
    rw [dDir_smul_dir, show dDir Dx g c = 0 from hg, mul_zero]

section Deriv

variable (hDx : PdExt Dx)
include hDx

theorem dDir_z (g : Idx m₁ m₂ m₃ → 𝕂) : dDir Dx g (zF 𝕂 T) = 0 := by
  have h : ∀ b, Dx b (zF 𝕂 T) = 0 := fun b => by
    have := hDx b (MvPolynomial.X none)
    rw [MvPolynomial.pderiv_X, Pi.single_apply, ite_eq_right_iff.2 (by simp), map_zero, map_zero] at this
    exact this
  simp [dDir, h]

theorem dDir_zpow_z (g : Idx m₁ m₂ m₃ → 𝕂) (n : ℤ) : dDir Dx g (zF 𝕂 T ^ n) = 0 := by
  have hz := dDir_z (T := T) hDx g
  rw [← dgD_apply] at hz ⊢
  have hp : ∀ k : ℕ, dgD Dx g (zF 𝕂 T ^ k) = 0 := fun k => by
    rw [Derivation.leibniz_pow, hz, smul_zero, smul_zero]
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, hp]
  · rw [_root_.zpow_neg, zpow_natCast, Derivation.leibniz_inv, hp, smul_zero]

/-- the entries of `τ_z` are constants for `∂/∂x` -/
theorem dDir_tau (g : Idx m₁ m₂ m₃ → 𝕂) (i j k : Idx m₁ m₂ m₃) :
    dDir Dx g (T.tauZ (zF 𝕂 T) i j k) = 0 := by
  have h := dDir_zpow_z (T := T) hDx g
  rcases i with i | i | i <;> rcases j with j | j | j <;> rcases k with k | k | k <;>
    simp [Trio.tauZ, altExtend, h, dDir_neg, dDir_zero, ← _root_.zpow_neg]

/-- **derivative of `τ_z(p, h, l)`** -/
theorem T3_dDir (g p h l : Idx m₁ m₂ m₃ → 𝕂) :
    dDir Dx g (T3 T 𝕂 p h l) =
      T3 T 𝕂 (dvec Dx g p) h l + T3 T 𝕂 p (dvec Dx g h) l + T3 T 𝕂 p h (dvec Dx g l) := by
  simp only [T3_eq_tauF, tauF, dDir_sum, dDir_mul, dDir_tau hDx, dvec, mul_zero, add_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => by ring

theorem dvec_x (g : Idx m₁ m₂ m₃ → 𝕂) : dvec Dx g (xF 𝕂 T) = g := by
  funext a
  simp only [dvec, dDir]
  have : ∀ b, Dx b (xF 𝕂 T a) = if a = b then 1 else 0 := fun b => pd_x hDx a b
  simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Deriv

/-! ### The chart input (N): normal form of the distinguished plane -/

section Static

variable {ED : EigenData T}

/-- **Chart input (N)** for the distinguished eigenform `s₀` (`w2-a6.tex`, `eq:w2-detrho` and
`prop:w2-planes`, read at the generic point; outline B3.5 `normalMaps` (i), (ii) with `K = K_{s₀}`, B3.16):
a listwise map `ν : D → K̄³` with `ν_i(e_i) = 1` (`π_i e_i = 0`) and `ρ ≠ 0` such that
`τ_z = ρ det(ν·, ν·, ν·)` on `K_{s₀} × K_{s₀} × D`, `ν` maps `K_{s₀}` onto `K̄³`, and the chart coordinates
`b_i = ν_i(x)` of the generic point are nonzero. -/
structure DistNormal (ED : EigenData T) (s₀ : Fin ED.n) where
  ρ : Kbar m₁ m₂ m₃
  ν : Fin 3 → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃
  e : Fin 3 → Idx m₁ m₂ m₃
  e_list : ∀ i, listOf (e i) = i
  list : ∀ i a, listOf a ≠ i → ν i a = 0
  normed : ∀ i, ν i (e i) = 1
  ρ_ne : ρ ≠ 0
  normal : Normalized (Kbar m₁ m₂ m₃) T ED.lam s₀ ρ ν
  onto : ∀ j : Fin 3, ∃ h ∈ jointSpace (Kbar m₁ m₂ m₃) T (ED.lam s₀), nvec ν h = Pi.single j 1
  at_x : ∀ i, nvec ν (xF (Kbar m₁ m₂ m₃) T) i ≠ 0

variable {s₀ : Fin ED.n} (N : DistNormal ED s₀)

theorem x_mem_K (s : Fin ED.n) : xF 𝕂 T ∈ jointSpace 𝕂 T (ED.lam s) :=
  ker_le_joint ED s xF_mem_ker

theorem DistNormal.sf {h l : Idx m₁ m₂ m₃ → 𝕂} (hh : h ∈ jointSpace 𝕂 T (ED.lam s₀))
    (hl : l ∈ jointSpace 𝕂 T (ED.lam s₀)) (p : Idx m₁ m₂ m₃ → 𝕂) :
    T3 T 𝕂 h l p = N.ρ * ((nvec N.ν h ⨯₃ nvec N.ν l) ⬝ᵥ nvec N.ν p) := by
  rw [T3_eq_tauF, ← N.normal h hh l hl p, simpleForm_eq]

theorem cross_single_dot (a c : Fin 3 → 𝕂) :
    (a ⨯₃ Pi.single 0 1) ⬝ᵥ c = a 2 * c 1 - a 1 * c 2 ∧
    (a ⨯₃ Pi.single 1 1) ⬝ᵥ c = a 0 * c 2 - a 2 * c 0 ∧
    (a ⨯₃ Pi.single 2 1) ⬝ᵥ c = a 1 * c 0 - a 0 * c 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  simp [crossProduct, dotProduct, Fin.sum_univ_three, Pi.single_apply] <;> ring

theorem single_cross_dot (c : Fin 3 → 𝕂) :
    (Pi.single 0 1 ⨯₃ Pi.single 1 1) ⬝ᵥ c = c 2 ∧ (Pi.single 1 1 ⨯₃ Pi.single 2 1) ⬝ᵥ c = c 0 ∧
    (Pi.single 2 1 ⨯₃ Pi.single 0 1) ⬝ᵥ c = c 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  simp [crossProduct, dotProduct, Fin.sum_univ_three, Pi.single_apply]

/-- a vector `ω`-orthogonal to `K_{s₀}` has `ν`-image parallel to `ν(x)` -/
theorem DistNormal.par {r : Idx m₁ m₂ m₃ → 𝕂}
    (hr : ∀ l ∈ jointSpace 𝕂 T (ED.lam s₀), T3 T 𝕂 (xF 𝕂 T) l r = 0) :
    nvec N.ν r = (nvec N.ν r 0 / nvec N.ν (xF 𝕂 T) 0) • nvec N.ν (xF 𝕂 T) := by
  set a := nvec N.ν (xF 𝕂 T)
  set c := nvec N.ν r
  have key : ∀ j, (a ⨯₃ Pi.single j 1) ⬝ᵥ c = 0 := fun j => by
    obtain ⟨h, hh, hν⟩ := N.onto j
    have := hr h hh
    rw [N.sf (x_mem_K s₀) hh, hν] at this
    exact (mul_eq_zero.1 this).resolve_left N.ρ_ne
  obtain ⟨e0, e1, e2⟩ := cross_single_dot a c
  have k1 := key 1; have k2 := key 2
  rw [e1] at k1; rw [e2] at k2
  have ha : a 0 ≠ 0 := N.at_x 0
  funext j
  fin_cases j
  · simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta]; field_simp
  · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one]; field_simp; linear_combination -k2
  · simp only [Pi.smul_apply, smul_eq_mul, Fin.reduceFinMk]; field_simp; linear_combination k1

/-- a vector of `K_{s₀}` with `ν = 0` lies in `H` -/
theorem DistNormal.ker_of {k : Idx m₁ m₂ m₃ → 𝕂} (hk : k ∈ jointSpace 𝕂 T (ED.lam s₀))
    (h0 : nvec N.ν k = 0) : k ∈ kerF 𝕂 T := by
  rw [← mem_ker_T3, LinearMap.mem_ker]
  refine LinearMap.ext fun p => ?_
  rw [N.sf (x_mem_K s₀) hk, h0, map_zero, zero_dotProduct, mul_zero]; rfl

/-- `ν_j` of a list-`i` vector vanishes for `j ≠ i` -/
theorem DistNormal.off {i j : Fin 3} (hij : j ≠ i) {d : Idx m₁ m₂ m₃ → 𝕂} (hd : d ∈ onList i) :
    nvec N.ν d j = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : listOf a = j
  · rw [hd a (by rw [ha]; exact hij), mul_zero]
  · rw [N.list j a ha, zero_mul]

/-- the sum of `H` and the joint spaces other than `s₀` -/
def Wsp (ED : EigenData T) (s₀ : Fin ED.n) : Submodule 𝕂 (Idx m₁ m₂ m₃ → 𝕂) :=
  kerF 𝕂 T ⊔ ⨆ s' ∈ ({s₀}ᶜ : Set (Fin ED.n)), jointSpace 𝕂 T (ED.lam s')

/-- vectors `ω`-orthogonal to `K_{s₀}` -/
def orthSp (ED : EigenData T) (s₀ : Fin ED.n) : Submodule 𝕂 (Idx m₁ m₂ m₃ → 𝕂) where
  carrier := {r | ∀ l ∈ jointSpace 𝕂 T (ED.lam s₀), T3 T 𝕂 (xF 𝕂 T) l r = 0}
  zero_mem' := fun l _ => by simp
  add_mem' := fun ha hb l hl => by rw [map_add, ha l hl, hb l hl, add_zero]
  smul_mem' := fun c r hr l hl => by rw [map_smul, hr l hl, smul_zero]

theorem Wsp_le_orth : Wsp ED s₀ ≤ orthSp ED s₀ := by
  have hT := T3_isAlt3 T 𝕂
  refine sup_le (fun r hr l _ => ?_) (iSup₂_le fun s' hs' r hr l hl => ?_)
  · rw [hT.swap23, LinearMap.mem_ker.1 ((mem_ker_T3 T 𝕂 r).2 hr)]; simp
  · exact joint_orth (fun h => hs' (by rw [h]; rfl)) hl hr

theorem ker_le_Wsp : kerF 𝕂 T ≤ Wsp ED s₀ := le_sup_left

/-- **the kernel of the list projection to `V_{s₀}` is `ker ν_i`** (`lem:w2-leaves`, "the projection of
`D_i` to `V_ℓ` is a line with kernel `ker ν_i ∩ D_i`") -/
theorem DistNormal.listKer_iff (hJ : ⨆ s, jointSpace 𝕂 T (ED.lam s) = ⊤) (i : Fin 3)
    (d : Idx m₁ m₂ m₃ → 𝕂) :
    d ∈ listKer 𝕂 T ED.lam i s₀ ↔ d ∈ onList i ∧ nvec N.ν d i = 0 := by
  have hx0 := N.at_x
  -- a list-`i` vector with `ν_i = 0` has `ν = 0`
  have hall : ∀ d ∈ onList i, nvec N.ν d i = 0 → nvec N.ν d = 0 := fun d hd h0 => by
    funext j
    by_cases hj : j = i
    · rw [hj, h0]; rfl
    · exact N.off hj hd
  constructor
  · rintro ⟨hd, hW⟩
    refine ⟨hd, ?_⟩
    have hp := N.par (Wsp_le_orth hW)
    set c := nvec N.ν d 0 / nvec N.ν (xF 𝕂 T) 0
    have hc : c = 0 := by
      have := congrFun hp (i + 1)
      rw [N.off (by simp) hd, Pi.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (hx0 _)
    rw [hp, hc, zero_smul]; rfl
  · rintro ⟨hd, h0⟩
    refine ⟨hd, ?_⟩
    have hdtop : d ∈ ⨆ s, jointSpace 𝕂 T (ED.lam s) := by rw [hJ]; trivial
    rw [iSup_split_single _ s₀] at hdtop
    obtain ⟨k, hk, r, hr, rfl⟩ := Submodule.mem_sup.1 hdtop
    have hrW : r ∈ Wsp ED s₀ := by
      refine Submodule.mem_sup_right ?_
      have hle : (⨆ (s' : Fin ED.n) (_ : s' ≠ s₀), jointSpace 𝕂 T (ED.lam s')) ≤
          ⨆ s' ∈ ({s₀}ᶜ : Set (Fin ED.n)), jointSpace 𝕂 T (ED.lam s') :=
        iSup₂_le fun s' hs' => le_iSup₂_of_le (f := fun s' (_ : s' ∈ ({s₀}ᶜ : Set (Fin ED.n))) =>
          jointSpace 𝕂 T (ED.lam s')) s' hs' le_rfl
      exact hle hr
    have hp := N.par (Wsp_le_orth hrW)
    set c := nvec N.ν r 0 / nvec N.ν (xF 𝕂 T) 0
    have hk' : k + c • xF 𝕂 T ∈ kerF 𝕂 T := by
      refine N.ker_of (Submodule.add_mem _ hk (Submodule.smul_mem _ _ (x_mem_K s₀))) ?_
      have h1 := hall _ hd h0
      rw [nvec_add, nvec_smul, ← hp, ← nvec_add]; exact h1
    have : k + r = (k + c • xF 𝕂 T) + (r - c • xF 𝕂 T) := by abel
    rw [this]
    exact Submodule.add_mem _ (ker_le_Wsp hk')
      (Submodule.sub_mem _ hrW (Submodule.smul_mem _ _ (ker_le_Wsp xF_mem_ker)))

/-- a list-`i` covector vanishing on `D_i ∩ ker ν_i` is `f(e_i) ν_i` -/
theorem DistNormal.eq_of_vanish {i : Fin 3} {f : Idx m₁ m₂ m₃ → 𝕂}
    (hoff : ∀ a, listOf a ≠ i → f a = 0)
    (hf : ∀ d ∈ onList i, nvec N.ν d i = 0 → ∑ a, f a * d a = 0) : f = f (N.e i) • N.ν i := by
  classical
  funext a
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases ha : listOf a = i
  · let d : Idx m₁ m₂ m₃ → 𝕂 := Pi.single a 1 - N.ν i a • Pi.single (N.e i) 1
    have hd : d ∈ onList i := fun b hb => by
      have hba : b ≠ a := fun h => hb (h ▸ ha)
      have hbe : b ≠ N.e i := fun h => hb (h ▸ N.e_list i)
      simp [d, hba, hbe]
    have hdi : nvec N.ν d i = 0 := by
      simp only [nvec, d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
      simp [Pi.single_apply, N.normed]
    have := hf d hd hdi
    simp only [d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib] at this
    simp [Pi.single_apply] at this
    linear_combination this
  · rw [hoff a ha, N.list i a ha, mul_zero]

/-- **every conormal of `(s₀, i)` is a multiple of `ν_i`** -/
theorem DistNormal.conormal_eq (hJ : ⨆ s, jointSpace 𝕂 T (ED.lam s) = ⊤) {i : Fin 3}
    {n : Idx m₁ m₂ m₃ → 𝕂} (hn : IsConormal 𝕂 T ED.lam i s₀ n) : n = n (N.e i) • N.ν i :=
  N.eq_of_vanish hn.2.1 fun d hd hdi => hn.2.2 d ((N.listKer_iff hJ i d).2 ⟨hd, hdi⟩)

include N in
/-- **B4.3u at `s₀`**: conormals of `(s₀, i)` are unique up to a factor -/
theorem DistNormal.conormalUnique (hJ : ⨆ s, jointSpace 𝕂 T (ED.lam s) = ⊤) :
    ∀ i : Fin 3, ∀ n n' : Idx m₁ m₂ m₃ → 𝕂, IsConormal 𝕂 T ED.lam i s₀ n →
      IsConormal 𝕂 T ED.lam i s₀ n' → ∃ c : 𝕂, n' = c • n := by
  intro i n n' hn hn'
  obtain ⟨c₁, rfl⟩ : ∃ c, n = c • N.ν i := ⟨_, N.conormal_eq hJ hn⟩
  obtain ⟨c₂, rfl⟩ : ∃ c, n' = c • N.ν i := ⟨_, N.conormal_eq hJ hn'⟩
  have hc₁ : c₁ ≠ 0 := fun h0 => hn.1 (by rw [h0, zero_smul])
  exact ⟨c₂ / c₁, by rw [smul_smul, div_mul_cancel₀ _ hc₁]⟩

end Static

/-! ### The chart input (C): constancy modulo `K_{s₀}` along `K_{s₀}`, and its consequences -/

section Const

variable {ED : EigenData T}

/-- **Chart input (C)** (`lem:w2-leaves`, paragraph "Nearby points of `K_y`": at `x' ∈ K_y` near `x` the
joint spaces are `K_y/H_{x'}` and the `V^χ ⊆ T/H₀`, so every `K_t(x') ⊆ K_y + R_χ` is constant modulo
`K_y = K_{s₀}`), as a statement on derivatives at the generic point: the derivative along `g ∈ K_{s₀}` of a
vector of `K_t` lies in `K_t + K_{s₀}`, for every eigenform `t`. -/
def DistConst (ED : EigenData T)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (s₀ : Fin ED.n) : Prop :=
  ∀ g ∈ jointSpace (Kbar m₁ m₂ m₃) T (ED.lam s₀), ∀ t : Fin ED.n,
    ∀ h ∈ jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t),
      dvec Dx g h ∈ jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t) ⊔ jointSpace (Kbar m₁ m₂ m₃) T (ED.lam s₀)

theorem dvec_add (g v w : Idx m₁ m₂ m₃ → 𝕂) : dvec Dx g (v + w) = dvec Dx g v + dvec Dx g w := by
  funext a; exact dDir_add g _ _

theorem dvec_smul (g : Idx m₁ m₂ m₃ → 𝕂) (c : 𝕂) (v : Idx m₁ m₂ m₃ → 𝕂) :
    dvec Dx g (c • v) = dDir Dx g c • v + c • dvec Dx g v := by
  funext a; simp only [dvec, Pi.smul_apply, smul_eq_mul, Pi.add_apply]; exact dDir_mul g _ _

theorem act_sup {σ : Gal m₁ m₂ m₃} {A B A' B' : Submodule 𝕂 (Idx m₁ m₂ m₃ → 𝕂)}
    (hA : ∀ v ∈ A, act σ v ∈ A') (hB : ∀ v ∈ B, act σ v ∈ B') {v : Idx m₁ m₂ m₃ → 𝕂} (hv : v ∈ A ⊔ B) :
    act σ v ∈ A' ⊔ B' := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [act_add]; exact Submodule.add_mem_sup (hA a ha) (hB b hb)

theorem act_dvec (hDx : PdExt Dx) (σ : Gal m₁ m₂ m₃) (g h : Idx m₁ m₂ m₃ → 𝕂) :
    act σ (dvec Dx (act σ.symm g) (act σ.symm h)) = dvec Dx g h := by
  funext a
  simp only [act, dvec]
  have := dDir_galois hDx σ g (σ.symm (h a))
  rw [AlgEquiv.apply_symm_apply] at this
  rw [← this]

/-- **(C) is transported by conjugation** to every `s` conjugate to `s₀` -/
theorem distConst_conj (hDx : PdExt Dx) {s₀ s : Fin ED.n} (hC : DistConst ED Dx s₀)
    {σ : Gal m₁ m₂ m₃} (hσ : Conj ED σ s₀ s) : DistConst ED Dx s := by
  intro g hg t h hh
  have hg' : act σ.symm g ∈ jointSpace 𝕂 T (ED.lam s₀) := hσ.symm.joint hg
  rw [← act_dvec hDx σ g h]
  by_cases hh0 : h ∈ kerF 𝕂 T
  · have hh' : act σ.symm h ∈ jointSpace 𝕂 T (ED.lam s₀) :=
      hσ.symm.joint (ker_le_joint ED s hh0)
    have h1 := hC _ hg' s₀ _ hh'
    rw [sup_idem] at h1
    exact Submodule.mem_sup_right (hσ.joint h1)
  · obtain ⟨t', ht'⟩ := exists_conj σ.symm t hh hh0
    have hh' : act σ.symm h ∈ jointSpace 𝕂 T (ED.lam t') := ht'.joint hh
    have h1 := hC _ hg' t' _ hh'
    have ht'' : Conj ED σ t' t := by
      have := ht'.symm; rwa [AlgEquiv.symm_symm] at this
    exact act_sup (fun v hv => ht''.joint hv) (fun v hv => hσ.joint hv) h1

/-- the derivative of `ρ (u × v)·w` -/
theorem dDir_triple (g : Idx m₁ m₂ m₃ → 𝕂) (ρ : 𝕂) (u v w : Fin 3 → 𝕂) :
    dDir Dx g (ρ * ((u ⨯₃ v) ⬝ᵥ w)) = dDir Dx g ρ * ((u ⨯₃ v) ⬝ᵥ w) +
      ρ * (((fun i => dDir Dx g (u i)) ⨯₃ v) ⬝ᵥ w + (u ⨯₃ fun i => dDir Dx g (v i)) ⬝ᵥ w +
        (u ⨯₃ v) ⬝ᵥ fun i => dDir Dx g (w i)) := by
  simp only [crossProduct, LinearMap.mk₂_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  simp only [dDir_mul, dDir_add, dDir_sub]
  ring

theorem dDir_nvec (g : Idx m₁ m₂ m₃ → 𝕂) (ν : Fin 3 → Idx m₁ m₂ m₃ → 𝕂) (h : Idx m₁ m₂ m₃ → 𝕂) :
    (fun i => dDir Dx g (nvec ν h i)) =
      nvec (fun i a => dDir Dx g (ν i a)) h + nvec ν (dvec Dx g h) := by
  funext i
  simp only [nvec, Pi.add_apply, dDir_sum, dDir_mul, Finset.sum_add_distrib, dvec]

theorem T3_cyc (a b c : Idx m₁ m₂ m₃ → 𝕂) : T3 T 𝕂 a b c = T3 T 𝕂 c a b := by
  have hT := T3_isAlt3 T 𝕂
  rw [hT.swap23, hT.swap12 c a b, neg_neg]

variable {s₀ : Fin ED.n} (N : DistNormal ED s₀) (hDx : PdExt Dx)

include hDx in
/-- the identity `(★)`: differentiating `τ = ρ det(ν·,ν·,ν·)` along a `g` that keeps `K_{s₀}` -/
theorem DistNormal.star {g : Idx m₁ m₂ m₃ → 𝕂}
    (hg : ∀ h ∈ jointSpace 𝕂 T (ED.lam s₀), dvec Dx g h ∈ jointSpace 𝕂 T (ED.lam s₀))
    {h l : Idx m₁ m₂ m₃ → 𝕂} (hh : h ∈ jointSpace 𝕂 T (ED.lam s₀))
    (hl : l ∈ jointSpace 𝕂 T (ED.lam s₀)) (p : Idx m₁ m₂ m₃ → 𝕂) :
    let dν := fun i a => dDir Dx g (N.ν i a)
    dDir Dx g N.ρ * ((nvec N.ν h ⨯₃ nvec N.ν l) ⬝ᵥ nvec N.ν p) +
      N.ρ * ((nvec dν h ⨯₃ nvec N.ν l) ⬝ᵥ nvec N.ν p + (nvec N.ν h ⨯₃ nvec dν l) ⬝ᵥ nvec N.ν p +
        (nvec N.ν h ⨯₃ nvec N.ν l) ⬝ᵥ nvec dν p) = 0 := by
  intro dν
  have e := congrArg (dDir Dx g) (N.sf hh hl p)
  rw [T3_dDir hDx, dDir_triple, N.sf (hg h hh) hl, N.sf hh (hg l hl), N.sf hh hl,
    dDir_nvec, dDir_nvec, dDir_nvec] at e
  simp only [map_add, LinearMap.add_apply, add_dotProduct, dotProduct_add] at e
  linear_combination -e

theorem nvec_dnu_off (g : Idx m₁ m₂ m₃ → 𝕂) {i j : Fin 3} (hij : j ≠ i) {d : Idx m₁ m₂ m₃ → 𝕂}
    (hd : d ∈ onList i) : nvec (fun i a => dDir Dx g (N.ν i a)) d j = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : listOf a = j
  · rw [hd a (by rw [ha]; exact hij), mul_zero]
  · simp only [N.list j a ha, dDir_zero, zero_mul]

include hDx in
/-- **`ν` and `ρ` are constant along `K_{s₀}`** -/
theorem DistNormal.const_self (hC : DistConst ED Dx s₀) {g : Idx m₁ m₂ m₃ → 𝕂}
    (hg : g ∈ jointSpace 𝕂 T (ED.lam s₀)) :
    (∀ i a, dDir Dx g (N.ν i a) = 0) ∧ dDir Dx g N.ρ = 0 := by
  have hgK : ∀ h ∈ jointSpace 𝕂 T (ED.lam s₀), dvec Dx g h ∈ jointSpace 𝕂 T (ED.lam s₀) :=
    fun h hh => by have := hC g hg s₀ h hh; rwa [sup_idem] at this
  set dν := fun i a => dDir Dx g (N.ν i a) with hdν
  have hν : ∀ i a, dν i a = 0 := by
    intro i
    have hv : dν i = dν i (N.e i) • N.ν i := by
      refine N.eq_of_vanish (fun a ha => ?_) fun d hd hdi => ?_
      · simp only [hdν, N.list i a ha, dDir_zero]
      · have hd0 : nvec N.ν d = 0 := by
          funext j; by_cases hj : j = i
          · rw [hj, hdi]; rfl
          · exact N.off hj hd
        obtain ⟨h1, hh1, hν1⟩ := N.onto (i + 1)
        obtain ⟨h2, hh2, hν2⟩ := N.onto (i + 2)
        have e := N.star hDx hgK hh1 hh2 d
        simp only [hd0, dotProduct_zero, mul_zero, zero_add, hν1, hν2] at e
        have e' : (Pi.single (i + 1) 1 ⨯₃ Pi.single (i + 2) 1) ⬝ᵥ nvec dν d = 0 :=
          (mul_eq_zero.1 e).resolve_left N.ρ_ne
        have hoff : ∀ j, j ≠ i → nvec dν d j = 0 := fun j hj => nvec_dnu_off N g hj hd
        obtain ⟨c0, c1, c2⟩ := single_cross_dot (nvec dν d)
        have : nvec dν d i = 0 := by
          fin_cases i
          · simpa using c1 ▸ e'
          · simpa using c2 ▸ e'
          · simpa using c0 ▸ e'
        exact this
    have h1 : dν i (N.e i) = 0 := by simp only [hdν, N.normed, dDir_one]
    intro a
    rw [hv, h1, zero_smul]; rfl
  refine ⟨hν, ?_⟩
  obtain ⟨h0, hh0, hν0⟩ := N.onto 0
  obtain ⟨h1, hh1, hν1⟩ := N.onto 1
  obtain ⟨h2, hh2, hν2⟩ := N.onto 2
  have e := N.star hDx hgK hh0 hh1 h2
  have hz : ∀ v, nvec (fun i a => dDir Dx g (N.ν i a)) v = 0 := fun v => by
    funext j; simp only [nvec]; exact Finset.sum_eq_zero fun a _ => by rw [show dDir Dx g (N.ν j a) = 0
      from hν j a, zero_mul]
  simp only [hz, map_zero, LinearMap.zero_apply, zero_dotProduct, dotProduct_zero, add_zero,
    mul_zero, hν0, hν1, hν2] at e
  have h3 := (single_cross_dot (Pi.single (2 : Fin 3) (1 : 𝕂))).1
  rw [h3] at e
  simpa using e

/-- the subspace `D_i ∩ (H + Σ_{s' ≠ s₀} K_{s'})` is stable under `d_g`, `g ∈ K_s`, `s ≠ s₀` -/
theorem Wsp_stable {s : Fin ED.n} (hs : s ≠ s₀) (hCs : DistConst ED Dx s) {g : Idx m₁ m₂ m₃ → 𝕂}
    (hg : g ∈ jointSpace 𝕂 T (ED.lam s)) {v : Idx m₁ m₂ m₃ → 𝕂} (hv : v ∈ Wsp ED s₀) :
    dvec Dx g v ∈ Wsp ED s₀ := by
  have hKs : ∀ s' ≠ s₀, jointSpace 𝕂 T (ED.lam s') ≤ Wsp ED s₀ := fun s' hs' =>
    le_sup_of_le_right (le_iSup₂_of_le (f := fun s' (_ : s' ∈ ({s₀}ᶜ : Set (Fin ED.n))) =>
      jointSpace 𝕂 T (ED.lam s')) s' hs' le_rfl)
  let W' : Submodule 𝕂 (Idx m₁ m₂ m₃ → 𝕂) :=
    { carrier := {v | v ∈ Wsp ED s₀ ∧ dvec Dx g v ∈ Wsp ED s₀}
      zero_mem' := ⟨Submodule.zero_mem _, by
        show dvec Dx g 0 ∈ _
        have : dvec Dx g (0 : Idx m₁ m₂ m₃ → 𝕂) = 0 := by funext a; exact dDir_zero g
        rw [this]; exact Submodule.zero_mem _⟩
      add_mem' := fun {v w} hv hw => ⟨Submodule.add_mem _ hv.1 hw.1, by
        rw [dvec_add]; exact Submodule.add_mem _ hv.2 hw.2⟩
      smul_mem' := fun c v hv => ⟨Submodule.smul_mem _ c hv.1, by
        rw [dvec_smul]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hv.1) (Submodule.smul_mem _ _ hv.2)⟩ }
  have hle : Wsp ED s₀ ≤ W' := by
    refine sup_le (fun h hh => ⟨ker_le_Wsp hh, ?_⟩) (iSup₂_le fun s' hs' h hh => ⟨hKs s' hs' hh, ?_⟩)
    · have := hCs g hg s h (ker_le_joint ED s hh)
      rw [sup_idem] at this
      exact hKs s hs this
    · exact sup_le (hKs s' hs') (hKs s hs) (hCs g hg s' h hh)
  exact (hle hv).2

include hDx in
/-- **`ν` and `ρ` are constant along `K_s`, `s ≠ s₀`**, given (C) at `s` -/
theorem DistNormal.const_other (hJ : ⨆ s, jointSpace 𝕂 T (ED.lam s) = ⊤) {s : Fin ED.n}
    (hs : s ≠ s₀) (hCs : DistConst ED Dx s) {g : Idx m₁ m₂ m₃ → 𝕂}
    (hg : g ∈ jointSpace 𝕂 T (ED.lam s)) :
    (∀ i a, dDir Dx g (N.ν i a) = 0) ∧ dDir Dx g N.ρ = 0 := by
  set dν := fun i a => dDir Dx g (N.ν i a) with hdν
  have hν : ∀ i a, dν i a = 0 := by
    intro i
    have hv : dν i = dν i (N.e i) • N.ν i := by
      refine N.eq_of_vanish (fun a ha => ?_) fun d hd hdi => ?_
      · simp only [hdν, N.list i a ha, dDir_zero]
      · have hW : d ∈ Wsp ED s₀ := ((N.listKer_iff hJ i d).2 ⟨hd, hdi⟩).2
        have hd' : dvec Dx g d ∈ onList i := fun a ha => by
          simp only [dvec, hd a ha, dDir_zero]
        have hdi' := ((N.listKer_iff hJ i (dvec Dx g d)).1 ⟨hd', Wsp_stable hs hCs hg hW⟩).2
        have e := congrFun (dDir_nvec (Dx := Dx) g N.ν d) i
        rw [hdi, dDir_zero, Pi.add_apply, hdi', add_zero] at e
        exact e.symm
    have h1 : dν i (N.e i) = 0 := by simp only [hdν, N.normed, dDir_one]
    intro a
    rw [hv, h1, zero_smul]; rfl
  refine ⟨hν, ?_⟩
  have hz : ∀ v, nvec (fun i a => dDir Dx g (N.ν i a)) v = 0 := fun v => by
    funext j; simp only [nvec]; exact Finset.sum_eq_zero fun a _ => by rw [show dDir Dx g (N.ν j a) = 0
      from hν j a, zero_mul]
  have hKs : jointSpace 𝕂 T (ED.lam s) ≤ Wsp ED s₀ :=
    le_sup_of_le_right (le_iSup₂_of_le (f := fun s' (_ : s' ∈ ({s₀}ᶜ : Set (Fin ED.n))) =>
      jointSpace 𝕂 T (ED.lam s')) s hs le_rfl)
  -- for `k ∈ K_{s₀} ⊔ K_s` the defect `τ(k, l, x) − ρ(νk × νl)·νx` vanishes
  have hdef : ∀ l ∈ jointSpace 𝕂 T (ED.lam s₀), ∀ k ∈ jointSpace 𝕂 T (ED.lam s₀) ⊔
      jointSpace 𝕂 T (ED.lam s),
      T3 T 𝕂 k l (xF 𝕂 T) = N.ρ * ((nvec N.ν k ⨯₃ nvec N.ν l) ⬝ᵥ nvec N.ν (xF 𝕂 T)) := by
    intro l hl k hk
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hk
    have hb1 : T3 T 𝕂 b l (xF 𝕂 T) = 0 := by
      rw [T3_cyc, joint_orth hs hb hl]
    have hb2 : (nvec N.ν b ⨯₃ nvec N.ν l) ⬝ᵥ nvec N.ν (xF 𝕂 T) = 0 := by
      rw [N.par (Wsp_le_orth (hKs hb)), map_smul, LinearMap.smul_apply, smul_dotProduct,
        dotProduct_comm, dot_self_cross, smul_zero]
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, N.sf ha hl, hb1, nvec_add, map_add,
      LinearMap.add_apply, add_dotProduct, hb2]
    ring
  obtain ⟨h1, hh1, hν1⟩ := N.onto 1
  obtain ⟨h2, hh2, hν2⟩ := N.onto 2
  have e := congrArg (dDir Dx g) (N.sf hh1 hh2 (xF 𝕂 T))
  have hd1 := hCs g hg s₀ h1 hh1
  have hd2 := hCs g hg s₀ h2 hh2
  rw [T3_dDir hDx, dDir_triple, dvec_x hDx, hdef h2 hh2 _ hd1, N.sf hh1 hh2 g,
    dDir_nvec, dDir_nvec, dDir_nvec, hz, hz, hz] at e
  have e2 : T3 T 𝕂 h1 (dvec Dx g h2) (xF 𝕂 T) =
      N.ρ * ((nvec N.ν h1 ⨯₃ nvec N.ν (dvec Dx g h2)) ⬝ᵥ nvec N.ν (xF 𝕂 T)) := by
    have hT := T3_isAlt3 T 𝕂
    have := hdef h1 hh1 _ hd2
    rw [hT.swap12, this, ← cross_anticomm]
    simp only [neg_dotProduct, mul_neg, neg_neg]
  rw [e2] at e
  simp only [zero_add, hν1, hν2, dvec_x hDx] at e
  have h3 := (single_cross_dot (nvec N.ν (xF 𝕂 T))).2.1
  rw [h3] at e
  have : dDir Dx g N.ρ * nvec N.ν (xF 𝕂 T) 0 = 0 := by linear_combination -e
  exact (mul_eq_zero.1 this).resolve_right (N.at_x 0)

end Const

/-! ### `cross`, the log input (L), the submersion input, and the record `Distinguished` -/

section Assembly

variable {ED : EigenData T} {s₀ : Fin ED.n}

/-- **`cross`** from (C): `τ(K_{s₀}, K_t, K_u) = 0` for `s₀, t, u` distinct (differentiate
`ω(K_t, K_u) = 0` along `K_{s₀}`) -/
theorem cross_of_const (hDx : PdExt Dx) (hC : DistConst ED Dx s₀) {t u : Fin ED.n} (h0t : s₀ ≠ t)
    (h0u : s₀ ≠ u) (htu : t ≠ u) {g h p : Idx m₁ m₂ m₃ → 𝕂} (hg : g ∈ jointSpace 𝕂 T (ED.lam s₀))
    (hh : h ∈ jointSpace 𝕂 T (ED.lam t)) (hp : p ∈ jointSpace 𝕂 T (ED.lam u)) :
    tauF 𝕂 T g h p = 0 := by
  have e := congrArg (dDir Dx g) (joint_orth htu hh hp)
  rw [T3_dDir hDx, dvec_x hDx, dDir_zero] at e
  have e1 : T3 T 𝕂 (xF 𝕂 T) (dvec Dx g h) p = 0 := by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hC g hg t h hh)
    rw [← hab, map_add, LinearMap.add_apply, joint_orth htu ha hp, joint_orth h0u hb hp, add_zero]
  have e2 : T3 T 𝕂 (xF 𝕂 T) h (dvec Dx g p) = 0 := by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hC g hg u p hp)
    rw [← hab, map_add, joint_orth htu hh ha, joint_orth (Ne.symm h0t) hh hb, add_zero]
  rw [e1, e2, add_zero, add_zero] at e
  rw [← T3_eq_tauF]; exact e

/-- **Chart input (L)** (`lem:w2-log`, first paragraph, on the chart `x = y + Σ b_i h_i` of `ℓ = s₀`):
lifts `h_j ∈ K_y = K_{s₀}` of the unit vectors under `ν`, with `(∂_a ν_i)(h_j) = 0` for `j ≠ i` (a multiple of
`Θ_i(·, h_j) = 0`: `lem:w2-central` (d), outline B3.7 (3)) and `(∂_a ν_i)(y) = 0` for the graph point
`y = x − Σ_j ν_j(x) h_j` (differentiate `ν_i(y) = 0` along the graph, `ν_i(dy) = 0`). -/
def DistLog (N : DistNormal ED s₀)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) : Prop :=
  ∃ hv : Fin 3 → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃,
    (∀ j, hv j ∈ jointSpace (Kbar m₁ m₂ m₃) T (ED.lam s₀)) ∧ (∀ j, nvec N.ν (hv j) = Pi.single j 1) ∧
    (∀ a (i j : Fin 3), i ≠ j → nvec (fun i b => Dx a (N.ν i b)) (hv j) i = 0) ∧
    ∀ a (i : Fin 3), nvec (fun i b => Dx a (N.ν i b))
      (xF (Kbar m₁ m₂ m₃) T - ∑ j, nvec N.ν (xF (Kbar m₁ m₂ m₃) T) j • hv j) i = 0

/-- **Chart input (Sub)** (`lem:w2-dual`, "Submersion": `n = ν` depends on the graph variables only,
listwise, and graph variables and `b` are local coordinates): the map `x ↦ (ν₁, ν₂, ν₃)` is a submersion
onto the product of its images (`Submersive` for `ν`). -/
def DistSub (N : DistNormal ED s₀)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) : Prop :=
  ∀ w : Fin 3 → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃, (∀ b, ∑ i, ∑ a, Dx b (N.ν i a) * w i a = 0) →
    ∀ i b, ∑ a, Dx b (N.ν i a) * w i a = 0

theorem dDir_single (a : Idx m₁ m₂ m₃) (c : 𝕂) : dDir Dx (Pi.single a 1) c = Dx a c := by
  classical
  simp [dDir, Pi.single_apply]

variable (N : DistNormal ED s₀)

theorem DistNormal.filter_sum (i : Fin 3) :
    ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = i), N.ν i a * xF 𝕂 T a =
      nvec N.ν (xF 𝕂 T) i := by
  rw [Finset.sum_filter, nvec]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rfl
  · rw [N.list i a h, zero_mul]

theorem DistNormal.sval_eq :
    Sval 𝕂 T N.ρ N.ν = N.ρ * (nvec N.ν (xF 𝕂 T) 0 * nvec N.ν (xF 𝕂 T) 1 * nvec N.ν (xF 𝕂 T) 2) := by
  rw [Sval, Fin.prod_univ_three, N.filter_sum, N.filter_sum, N.filter_sum]

theorem DistNormal.sval_ne : Sval 𝕂 T N.ρ N.ν ≠ 0 := by
  rw [N.sval_eq]
  exact mul_ne_zero N.ρ_ne (mul_ne_zero (mul_ne_zero (N.at_x 0) (N.at_x 1)) (N.at_x 2))

/-- **`α_i = d_i log S`** from (L) (`lem:w2-log`, first paragraph) -/
theorem DistNormal.logEq (hDx : PdExt Dx) (hL : DistLog N Dx) :
    ∀ i a, listOf a = i → alphaLog 𝕂 T N.ν i a * Sval 𝕂 T N.ρ N.ν = Dx a (Sval 𝕂 T N.ρ N.ν) := by
  obtain ⟨hv, hvK, hvν, hoff, hy⟩ := hL
  intro i a ha
  set ea : Idx m₁ m₂ m₃ → 𝕂 := Pi.single a 1
  set b := nvec N.ν (xF 𝕂 T) with hb_def
  set dν := fun i c => Dx a (N.ν i c)
  have hdν : (fun i c => dDir Dx ea (N.ν i c)) = dν := by funext i c; exact dDir_single a _
  -- `ρ = τ(h₀, h₁, h₂)`
  have hρ : N.ρ = T3 T 𝕂 (hv 0) (hv 1) (hv 2) := by
    rw [N.sf (hvK 0) (hvK 1), hvν, hvν, hvν, (single_cross_dot _).1]; simp
  -- `∂_a ρ = −ρ Σ_j (∂_a ν_j)(h_j)`
  have hq : ∀ j, nvec N.ν (dvec Dx ea (hv j)) j = -nvec dν (hv j) j := fun j => by
    have e := congrFun (dDir_nvec (Dx := Dx) ea N.ν (hv j)) j
    rw [hvν, hdν, Pi.add_apply] at e
    have e0 : dDir Dx ea ((Pi.single j (1 : 𝕂) : Fin 3 → 𝕂) j) = 0 := by
      rw [Pi.single_eq_same, dDir_one]
    rw [e0] at e
    linear_combination -e
  have t0 : T3 T 𝕂 (dvec Dx ea (hv 0)) (hv 1) (hv 2) = N.ρ * nvec N.ν (dvec Dx ea (hv 0)) 0 := by
    rw [T3_cyc, T3_cyc, N.sf (hvK 1) (hvK 2), hvν, hvν, (single_cross_dot _).2.1]
  have t1 : T3 T 𝕂 (hv 0) (dvec Dx ea (hv 1)) (hv 2) = N.ρ * nvec N.ν (dvec Dx ea (hv 1)) 1 := by
    rw [T3_cyc, N.sf (hvK 2) (hvK 0), hvν, hvν, (single_cross_dot _).2.2]
  have t2 : T3 T 𝕂 (hv 0) (hv 1) (dvec Dx ea (hv 2)) = N.ρ * nvec N.ν (dvec Dx ea (hv 2)) 2 := by
    rw [N.sf (hvK 0) (hvK 1), hvν, hvν, (single_cross_dot _).1]
  have hdρ : Dx a N.ρ = -N.ρ * (nvec dν (hv 0) 0 + nvec dν (hv 1) 1 + nvec dν (hv 2) 2) := by
    rw [← dDir_single]
    change dDir Dx ea N.ρ = _
    have e := congrArg (dDir Dx ea) hρ
    rw [T3_dDir hDx, t0, t1, t2, hq, hq, hq] at e
    rw [e]; ring
  -- `(∂_a ν_j)(x) = b_j (∂_a ν_j)(h_j)`
  have hx : ∀ j, nvec dν (xF 𝕂 T) j = b j * nvec dν (hv j) j := fun j => by
    have e := hy a j
    rw [nvec_sub] at e
    have hs : nvec dν (∑ k, b k • hv k) j = ∑ k, b k * nvec dν (hv k) j := by
      simp only [nvec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => by ring
    rw [Pi.sub_apply, hs, Finset.sum_eq_single j (fun k _ hk => by rw [hoff a j k (Ne.symm hk), mul_zero])
      (by simp)] at e
    linear_combination e
  -- `∂_a b_j = (∂_a ν_j)(x) + ν_j(e_a)`
  have hb : ∀ j, Dx a (b j) = nvec dν (xF 𝕂 T) j + N.ν j a := fun j => by
    have e := congrFun (dDir_nvec (Dx := Dx) ea N.ν (xF 𝕂 T)) j
    rw [dvec_x hDx, hdν, Pi.add_apply] at e
    rw [← dDir_single]
    change dDir Dx ea (nvec N.ν (xF 𝕂 T) j) = _
    rw [e]
    congr 1
    classical
    simp [nvec, ea, Pi.single_apply]
  have hn : ∀ j, j ≠ i → N.ν j a = 0 := fun j hj => N.list j a (by rw [ha]; exact Ne.symm hj)
  have hα : alphaLog 𝕂 T N.ν i a = N.ν i a / b i := by rw [alphaLog, N.filter_sum]
  rw [hα, N.sval_eq, ← hb_def]
  have hb0 : b 0 ≠ 0 := N.at_x 0
  have hb1 : b 1 ≠ 0 := N.at_x 1
  have hb2 : b 2 ≠ 0 := N.at_x 2
  rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, hdρ, hb, hb, hb, hx, hx, hx]
  simp only [smul_eq_mul]
  fin_cases i
  · rw [hn 1 (by decide), hn 2 (by decide)]
    simp only [Fin.zero_eta]
    field_simp
    ring
  · rw [hn 0 (by decide), hn 2 (by decide)]
    simp only [Fin.mk_one]
    field_simp
    ring
  · rw [hn 0 (by decide), hn 1 (by decide)]
    simp only [Fin.reduceFinMk]
    field_simp
    ring

/-- the active form of `s₀` -/
def DistNormal.toAF (hDx : PdExt Dx) (hJ : ⨆ s, jointSpace 𝕂 T (ED.lam s) = ⊤) {Δ : Finset (Fin ED.n)}
    (horb : ED.IsOrbit ↑Δ) (hs₀ : s₀ ∈ Δ) (hC : DistConst ED Dx s₀) : ActiveForm ED Δ Dx s₀ where
  ρ := N.ρ
  nv := N.ν
  e := N.e
  e_list := N.e_list
  conormal := fun i => ⟨fun h0 => by have := N.normed i; rw [h0] at this; simp at this,
    N.list i, fun d hd => ((N.listKer_iff hJ i d).1 hd).2⟩
  normed := N.normed
  ρ_ne := N.ρ_ne
  normalized := N.normal
  const_nv := fun g hg i a => by
    have hle : Gsp ED Δ ≤ killSp Dx (N.ν i a) := iSup₂_le fun s hs v hv => by
      by_cases h : s = s₀
      · subst h; exact (N.const_self hDx hC hv).1 i a
      · obtain ⟨σ, hσ⟩ := conj_of_orbit horb hs₀ hs
        exact (N.const_other hDx hJ h (distConst_conj hDx hC hσ) hv).1 i a
    exact hle hg
  const_ρ := fun g hg => by
    have hle : Gsp ED Δ ≤ killSp Dx N.ρ := iSup₂_le fun s hs v hv => by
      by_cases h : s = s₀
      · subst h; exact (N.const_self hDx hC hv).2
      · obtain ⟨σ, hσ⟩ := conj_of_orbit horb hs₀ hs
        exact (N.const_other hDx hJ h (distConst_conj hDx hC hσ) hv).2
    exact hle hg

/-- **`Distinguished` from the chart inputs (N), (C), (L), (Sub)** -/
def distinguished_of (hDx : PdExt Dx) (hJ : ⨆ s, jointSpace 𝕂 T (ED.lam s) = ⊤)
    {Δ : Finset (Fin ED.n)} (horb : ED.IsOrbit ↑Δ) (hs₀ : s₀ ∈ Δ) (hC : DistConst ED Dx s₀)
    (hL : DistLog N Dx) (hSub : DistSub N Dx) : Distinguished ED Δ Dx s₀ where
  AF := N.toAF hDx hJ horb hs₀ hC
  S_ne := N.sval_ne
  logEq := N.logEq hDx hL
  submersive := hSub
  cross := fun t _ u h0t h0u htu g hg h hh p hp => cross_of_const hDx hC h0t h0u htu hg hh hp

include N in
/-- **B4.3u**: conormals of `(t, i)` are unique up to a factor, for every `t` conjugate to `s₀` -/
theorem conormalUnique_conj (hJ : ⨆ s, jointSpace 𝕂 T (ED.lam s) = ⊤) {t : Fin ED.n}
    {σ : Gal m₁ m₂ m₃} (hσ : Conj ED σ s₀ t) :
    ∀ i : Fin 3, ∀ n n' : Idx m₁ m₂ m₃ → 𝕂, IsConormal 𝕂 T ED.lam i t n →
      IsConormal 𝕂 T ED.lam i t n' → ∃ c : 𝕂, n' = c • n := by
  have pull : ∀ i n, IsConormal 𝕂 T ED.lam i t n → IsConormal 𝕂 T ED.lam i s₀ (act σ.symm n) := by
    intro i n ⟨h1, h2, h3⟩
    refine ⟨fun h0 => h1 (by rw [← act_symm σ n, h0, act_zero]), fun a ha => by
      show σ.symm _ = 0; rw [h2 a ha, map_zero], fun d hd => ?_⟩
    have h4 := congrArg σ.symm (h3 _ (act_listKer hσ i hd))
    simpa only [map_sum, map_mul, act, AlgEquiv.symm_apply_apply, map_zero] using h4
  intro i n n' hn hn'
  obtain ⟨c, hc⟩ := N.conormalUnique hJ i _ _ (pull i n hn) (pull i n' hn')
  refine ⟨σ c, ?_⟩
  have := congrArg (act σ) hc
  rwa [act_symm, act_smul, act_symm] at this

end Assembly

/-! ### For the active orbit of B3.17 -/

section Orbit

/-- **B4.3, B4.4, B4.6 for every `s ∈ Δ`** (`section4_of_active`), from the chart inputs at one `s₀ ∈ Δ` -/
theorem section4_of_chart (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (hΔ : IsPositiveActive MM S3 ED Δ)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
    {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ) (N : DistNormal ED s₀) (hC : DistConst ED Dx s₀)
    (hL : DistLog N Dx) (hSub : DistSub N Dx) :
    ∃ AF : ∀ s : Δ, ActiveForm ED Δ Dx s.1, (∀ s, Section4 (AF s)) ∧
      ∀ g ∈ Gsp ED Δ, ∀ h ∈ Gsp ED Δ, ∀ p,
        tauF 𝕂 MM.T g h p = ∑ s : Δ, simpleForm 𝕂 (AF s).ρ (AF s).nv g h p := by
  obtain ⟨_, _, _, _, _, _, _, horb, _, _⟩ := id hΔ
  exact section4_of_active MM S3 ED Δ hΔ Dx hDx hs₀
    (distinguished_of N hDx (jointDecomp_proof MM ED) horb hs₀ hC hL hSub)

/-- **B4.3** (corrected statement `ActiveLeavesStmt`, the cover argument finding 5) from the chart inputs -/
theorem activeLeaves_of_chart (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (hΔ : IsPositiveActive MM S3 ED Δ)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
    {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ) (N : DistNormal ED s₀) (hC : DistConst ED Dx s₀)
    (hL : DistLog N Dx) (hSub : DistSub N Dx) : ActiveLeavesStmt MM ED Δ Dx := by
  obtain ⟨_, _, _, _, _, _, _, horb, _, _⟩ := id hΔ
  exact activeLeaves_corrected MM S3 ED Δ hΔ Dx hDx hs₀
    (distinguished_of N hDx (jointDecomp_proof MM ED) horb hs₀ hC hL hSub)

/-- **B4.3u** (`ConormalUnique` of `S45/Canon`, written out) for every `t ∈ Δ`, from the chart input (N) at
one `s₀ ∈ Δ` -/
theorem conormalUnique_of_chart (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (hΔ : IsPositiveActive MM S3 ED Δ) {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ)
    (N : DistNormal ED s₀) :
    ∀ t ∈ Δ, ∀ i : Fin 3, ∀ n n' : Idx m₁ m₂ m₃ → 𝕂, IsConormal 𝕂 MM.T ED.lam i t n →
      IsConormal 𝕂 MM.T ED.lam i t n' → ∃ c : 𝕂, n' = c • n := by
  obtain ⟨_, _, _, _, _, _, _, horb, _, _⟩ := id hΔ
  intro t ht
  obtain ⟨σ, hσ⟩ := conj_of_orbit horb hs₀ ht
  exact conormalUnique_conj N (jointDecomp_proof MM ED) hσ

end Orbit

end S45

end Circle
