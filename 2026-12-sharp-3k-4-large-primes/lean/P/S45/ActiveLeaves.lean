import P.S45.Galois

/-!
# S45/ActiveLeaves — B4.3 from the distinguished active plane (activeleaves.md l.27–140)

`activeLeaves_of`: if one `s₀ ∈ Δ` has an `ActiveForm` and `τ_z(K_{s₀}, K_t, K_u) = 0` for `t ∈ Δ` and `s₀, t, u`
distinct, then every `s ∈ Δ` has one, and `τ_z = Σ_{s∈Δ} σ_s` on `G × G × D`. The two inputs are the statements read
off on the graph chart for the distinguished plane (l.27–112 and 125–137); the rest is conjugation and algebra.

**Finding.** `activeLeaves` asks for an `ActiveForm` for *every* index `s`, also inactive ones. By
`ActiveForm.finrank_le` an `ActiveForm` for `s` forces `dim K_s ≤ dim H + 2`; for an inactive eigenform with
`d_s ≥ 2` (`dim K_s/H = 2 d_s`), which nothing excludes, there is none. The source claims the forms for `s ∈ Δ` only.

## Assembly (former S45/Distinguished, S45/ActiveStmt)
`Distinguished ED Δ Dx s₀` lists what has to be read off on the graph chart for the distinguished eigenform `s₀`.
`section4_of` derives, for every `s ∈ Δ`: an `ActiveForm` (B4.3 (i), (ii)), `τ_z = Σ_{s∈Δ} σ_s` on `G × G × D`
(B4.3 (iii)), the logarithmic equations (B4.4) and the dual potential (B4.6, with the source's `L_i`).
The hypotheses on `Δ` are consequences of `IsPositiveActive` (`section4_of_active`).
`ActiveLeavesStmt` is `activeLeaves` with the active forms indexed by `Δ` only (finding 5 of
An `ActiveForm` for an inactive eigenform with `d_s ≥ 2` cannot exist,
`ActiveForm.finrank_le`). `activeLeaves_corrected` proves it from the chart input `Distinguished` for one
`s₀ ∈ Δ`.
-/

open Matrix Module CommutingOps

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {ED : EigenData T}

local notation "𝕂" => Kbar m₁ m₂ m₃

variable {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}
variable {Δ : Finset (Fin ED.n)}

theorem nvec_add (nv : Fin 3 → Idx m₁ m₂ m₃ → 𝕂) (z w : Idx m₁ m₂ m₃ → 𝕂) :
    nvec nv (z + w) = nvec nv z + nvec nv w := by
  funext i; simp [nvec, mul_add, Finset.sum_add_distrib]

theorem xF_mem_ker : xF 𝕂 T ∈ kerF 𝕂 T := (mem_ker_T3 T 𝕂 _).1 (by
  rw [LinearMap.mem_ker]; refine LinearMap.ext fun v => ?_; rw [(T3_isAlt3 T 𝕂).h12]; rfl)

/-! ### The dimension of `K_s` -/

/-- an `ActiveForm` for `s` forces `dim K_s ≤ dim H + 2` -/
theorem _root_.Circle.ActiveForm.finrank_le {s : Fin ED.n} (AF : ActiveForm ED Δ Dx s) :
    finrank 𝕂 (jointSpace 𝕂 T (ED.lam s)) ≤ finrank 𝕂 (kerF 𝕂 T) + 2 := by
  let N : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] (Fin 3 → 𝕂) :=
    { toFun := nvec AF.nv
      map_add' := nvec_add AF.nv
      map_smul' := fun c z => nvec_smul AF.nv c z }
  let P := jointSpace 𝕂 T (ED.lam s)
  have hxP : xF 𝕂 T ∈ P := ker_le_joint ED s xF_mem_ker
  have h1 := finrank_map_add_inf_ker N P
  have h2 : finrank 𝕂 (P.map N) ≤ 3 := by
    have := Submodule.finrank_le (P.map N)
    rwa [finrank_fintype_fun_eq_card, Fintype.card_fin] at this
  -- a vector of `K_s` with `n = 0` lies in `H`
  have h3 : P ⊓ LinearMap.ker N ≤ kerF 𝕂 T := by
    rintro l ⟨hl, hl0⟩
    have hl0' : nvec AF.nv l = 0 := hl0
    rw [← mem_ker_T3, LinearMap.mem_ker]
    refine LinearMap.ext fun p => ?_
    rw [T3_eq_tauF, ← AF.normalized _ hxP l hl p, simpleForm_eq, hl0']
    simp
  by_cases hx : nvec AF.nv (xF 𝕂 T) = 0
  · -- then `ω = 0` on `K_s`
    have h4 : P ≤ kerF 𝕂 T := by
      intro l hl
      rw [← mem_ker_T3, LinearMap.mem_ker]
      refine LinearMap.ext fun p => ?_
      rw [T3_eq_tauF, ← AF.normalized _ hxP l hl p, simpleForm_eq, hx]
      simp
    have := Submodule.finrank_mono h4
    change finrank 𝕂 P ≤ _
    omega
  · have h4 : P ⊓ LinearMap.ker N < kerF 𝕂 T :=
      lt_of_le_of_ne h3 fun h => hx (by
        have : xF 𝕂 T ∈ P ⊓ LinearMap.ker N := h ▸ xF_mem_ker
        exact this.2)
    have h5 := Submodule.finrank_lt_finrank_of_lt h4
    change finrank 𝕂 P ≤ _
    omega

/-! ### Parallel normal coordinates -/

/-- a vector in the plane of `a, b` and of `a, c`, for independent `a, b, c`, is a multiple of `a` -/
theorem parallel_of {a b c v : Fin 3 → 𝕂} (h0 : (a ⨯₃ b) ⬝ᵥ c ≠ 0) (h1 : (a ⨯₃ b) ⬝ᵥ v = 0)
    (h2 : (a ⨯₃ c) ⬝ᵥ v = 0) : ∃ r : 𝕂, v = r • a := by
  refine ⟨((v ⨯₃ b) ⬝ᵥ c) / ((a ⨯₃ b) ⬝ᵥ c), ?_⟩
  have key : ∀ i, ((a ⨯₃ b) ⬝ᵥ c) * v i = ((v ⨯₃ b) ⬝ᵥ c) * a i - ((a ⨯₃ c) ⬝ᵥ v) * b i +
      ((a ⨯₃ b) ⬝ᵥ v) * c i := by
    obtain ⟨x0, x1, x2⟩ := cross_comp a b
    obtain ⟨y0, y1, y2⟩ := cross_comp a c
    obtain ⟨z0, z1, z2⟩ := cross_comp v b
    intro i
    simp only [dotProduct, Fin.sum_univ_three, x0, x1, x2, y0, y1, y2, z0, z1, z2]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring
  funext i
  have h3 := key i
  rw [h1, h2] at h3
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff h0]
  linear_combination h3

/-- a vector of another joint space has normal coordinates proportional to those of `x` -/
theorem nvec_parallel (MMpos : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃) {r u : Fin ED.n} (hd : ED.d r ≠ 0)
    (AF : ActiveForm ED Δ Dx r) (hru : r ≠ u) {v : Idx m₁ m₂ m₃ → 𝕂}
    (hv : v ∈ jointSpace 𝕂 T (ED.lam u)) : ∃ c : 𝕂, nvec AF.nv v = c • nvec AF.nv (xF 𝕂 T) := by
  have hxr : xF 𝕂 T ∈ jointSpace 𝕂 T (ED.lam r) := ker_le_joint ED r xF_mem_ker
  have hσ : ∀ a ∈ jointSpace 𝕂 T (ED.lam r), ∀ p, AF.ρ *
      ((nvec AF.nv (xF 𝕂 T) ⨯₃ nvec AF.nv a) ⬝ᵥ nvec AF.nv p) = T3 T 𝕂 (xF 𝕂 T) a p :=
    fun a ha p => by rw [← simpleForm_eq, T3_eq_tauF]; exact AF.normalized _ hxr a ha p
  obtain ⟨z, hz, hz0, -⟩ := exists_eigenvector hd (xF 𝕂 T) (xF_mem_ker (T := T))
  -- `z` pairs nontrivially with `K_r`
  obtain ⟨w, hw, hzw⟩ : ∃ w ∈ jointSpace 𝕂 T (ED.lam r), T3 T 𝕂 (xF 𝕂 T) z w ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hz0
    rw [← mem_ker_T3, LinearMap.mem_ker, ← LinearMap.ker_eq_top, eq_top_iff,
      ← jointDecomp_of ED MMpos.1 MMpos.2.1 MMpos.2.2]
    refine iSup_le fun t w hw => ?_
    rw [LinearMap.mem_ker]
    by_cases ht : r = t
    · subst ht; exact hn w hw
    · exact joint_orth ht hz hw
  refine parallel_of (b := nvec AF.nv z) (c := nvec AF.nv w) ?_ ?_ ?_
  · intro h0; apply hzw; rw [← hσ z hz w, h0, mul_zero]
  · refine (mul_eq_zero.1 ((hσ z hz v).trans (joint_orth hru hz hv))).resolve_left AF.ρ_ne
  · refine (mul_eq_zero.1 ((hσ w hw v).trans (joint_orth hru hw hv))).resolve_left AF.ρ_ne

/-! ### The identity `τ = Σ σ_s` -/

theorem sf_swap23 (ρ : 𝕂) (nv : Fin 3 → Idx m₁ m₂ m₃ → 𝕂) (a b c : Idx m₁ m₂ m₃ → 𝕂) :
    simpleForm 𝕂 ρ nv a c b = -simpleForm 𝕂 ρ nv a b c := by
  rw [simpleForm_eq, simpleForm_eq]
  obtain ⟨x0, x1, x2⟩ := cross_comp (nvec nv a) (nvec nv b)
  obtain ⟨y0, y1, y2⟩ := cross_comp (nvec nv a) (nvec nv c)
  simp only [dotProduct, Fin.sum_univ_three, x0, x1, x2, y0, y1, y2]; ring

theorem sf_swap12 (ρ : 𝕂) (nv : Fin 3 → Idx m₁ m₂ m₃ → 𝕂) (a b c : Idx m₁ m₂ m₃ → 𝕂) :
    simpleForm 𝕂 ρ nv b a c = -simpleForm 𝕂 ρ nv a b c := by
  rw [simpleForm_eq, simpleForm_eq]
  obtain ⟨x0, x1, x2⟩ := cross_comp (nvec nv a) (nvec nv b)
  obtain ⟨y0, y1, y2⟩ := cross_comp (nvec nv b) (nvec nv a)
  simp only [dotProduct, Fin.sum_univ_three, x0, x1, x2, y0, y1, y2]; ring

/-- `σ` vanishes when two arguments have normal coordinates proportional to the same vector -/
theorem sf_zero12 (ρ : 𝕂) (nv : Fin 3 → Idx m₁ m₂ m₃ → 𝕂) {a b : Idx m₁ m₂ m₃ → 𝕂} {w : Fin 3 → 𝕂}
    (ha : ∃ c : 𝕂, nvec nv a = c • w) (hb : ∃ c : 𝕂, nvec nv b = c • w)
    (p : Idx m₁ m₂ m₃ → 𝕂) : simpleForm 𝕂 ρ nv a b p = 0 := by
  obtain ⟨c, hc⟩ := ha; obtain ⟨c', hc'⟩ := hb
  rw [simpleForm_eq, hc, hc', map_smul, LinearMap.map_smul, LinearMap.smul_apply, cross_self]
  simp

theorem sf_zero13 (ρ : 𝕂) (nv : Fin 3 → Idx m₁ m₂ m₃ → 𝕂) {a b : Idx m₁ m₂ m₃ → 𝕂} {w : Fin 3 → 𝕂}
    (ha : ∃ c : 𝕂, nvec nv a = c • w) (hb : ∃ c : 𝕂, nvec nv b = c • w)
    (p : Idx m₁ m₂ m₃ → 𝕂) : simpleForm 𝕂 ρ nv a p b = 0 := by
  rw [sf_swap23, sf_zero12 ρ nv ha hb, neg_zero]

theorem sf_zero23 (ρ : 𝕂) (nv : Fin 3 → Idx m₁ m₂ m₃ → 𝕂) {a b : Idx m₁ m₂ m₃ → 𝕂} {w : Fin 3 → 𝕂}
    (ha : ∃ c : 𝕂, nvec nv a = c • w) (hb : ∃ c : 𝕂, nvec nv b = c • w)
    (p : Idx m₁ m₂ m₃ → 𝕂) : simpleForm 𝕂 ρ nv p a b = 0 := by
  rw [sf_swap12, sf_zero13 ρ nv ha hb, neg_zero]

/-- `σ` as a trilinear map -/
def sfL (ρ : 𝕂) (nv : Fin 3 → Idx m₁ m₂ m₃ → 𝕂) :
    (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] 𝕂 where
  toFun a := LinearMap.mk₂ 𝕂 (simpleForm 𝕂 ρ nv a)
    (fun b b' c => by simp only [simpleForm_eq, nvec_add, map_add, add_dotProduct, mul_add])
    (fun r b c => by
      simp only [simpleForm_eq, nvec_smul, map_smul, smul_dotProduct, smul_eq_mul]; ring)
    (fun b c c' => by simp only [simpleForm_eq, nvec_add, dotProduct_add, mul_add])
    (fun r b c => by simp only [simpleForm_eq, nvec_smul, dotProduct_smul, smul_eq_mul]; ring)
  map_add' a a' := by
    refine LinearMap.ext₂ fun b c => ?_
    simp only [LinearMap.mk₂_apply, LinearMap.add_apply, simpleForm_eq, nvec_add, map_add,
      add_dotProduct, mul_add]
  map_smul' r a := by
    refine LinearMap.ext₂ fun b c => ?_
    simp only [LinearMap.mk₂_apply, LinearMap.smul_apply, simpleForm_eq, nvec_smul, map_smul,
      smul_dotProduct, smul_eq_mul, RingHom.id_apply]
    ring

theorem sfL_apply (ρ : 𝕂) (nv : Fin 3 → Idx m₁ m₂ m₃ → 𝕂) (a b c : Idx m₁ m₂ m₃ → 𝕂) :
    sfL ρ nv a b c = simpleForm 𝕂 ρ nv a b c := rfl

/-- `τ_z = Σ_{s∈Δ} σ_s` on `G × G × D` -/
theorem tau_eq_sum (hpos : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃) (hd : ∀ s ∈ Δ, ED.d s ≠ 0)
    (AF : ∀ s : Δ, ActiveForm ED Δ Dx s.1)
    (hcross : ∀ s ∈ Δ, ∀ t ∈ Δ, ∀ u, s ≠ t → s ≠ u → t ≠ u → ∀ g ∈ jointSpace 𝕂 T (ED.lam s),
      ∀ h ∈ jointSpace 𝕂 T (ED.lam t), ∀ p ∈ jointSpace 𝕂 T (ED.lam u),
      p ∉ kerF 𝕂 T → T3 T 𝕂 g h p = 0) :
    ∀ g ∈ Gsp ED Δ, ∀ h ∈ Gsp ED Δ, ∀ p,
      tauF 𝕂 T g h p = ∑ s : Δ, simpleForm 𝕂 (AF s).ρ (AF s).nv g h p := by
  classical
  have hT := T3_isAlt3 T 𝕂
  let E : (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] (Idx m₁ m₂ m₃ → 𝕂) →ₗ[𝕂] 𝕂 :=
    T3 T 𝕂 + ∑ s : Δ, sfL (-(AF s).ρ) (AF s).nv
  have hE : ∀ g h p, E g h p = T3 T 𝕂 g h p - ∑ s : Δ, simpleForm 𝕂 (AF s).ρ (AF s).nv g h p := by
    intro g h p
    simp only [E, LinearMap.add_apply, LinearMap.sum_apply, sfL_apply, simpleForm, neg_mul,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  -- the parallel property
  have par : ∀ (r : Δ) (u : Fin ED.n), r.1 ≠ u → ∀ v ∈ jointSpace 𝕂 T (ED.lam u),
      ∃ c : 𝕂, nvec (AF r).nv v = c • nvec (AF r).nv (xF 𝕂 T) := fun r u hru v hv =>
    nvec_parallel hpos (hd r.1 r.2) (AF r) hru hv
  have norm : ∀ (s : Δ), ∀ g ∈ jointSpace 𝕂 T (ED.lam s.1), ∀ h ∈ jointSpace 𝕂 T (ED.lam s.1), ∀ p,
      simpleForm 𝕂 (AF s).ρ (AF s).nv g h p = T3 T 𝕂 g h p := fun s g hg h hh p => by
    rw [T3_eq_tauF]; exact (AF s).normalized g hg h hh p
  have base : ∀ s : Δ, ∀ g ∈ jointSpace 𝕂 T (ED.lam s.1), ∀ t : Δ, ∀ h ∈ jointSpace 𝕂 T (ED.lam t.1),
      ∀ u, ∀ p ∈ jointSpace 𝕂 T (ED.lam u), E g h p = 0 := by
    intro s g hg t h hh u p hp
    rw [hE, sub_eq_zero]
    by_cases hst : s = t
    · subst hst
      rw [Finset.sum_eq_single s (fun r _ hr => ?_) (by simp), norm s g hg h hh p]
      have hr' : r.1 ≠ s.1 := fun h => hr (Subtype.ext h)
      exact sf_zero12 _ _ (par r _ hr' g hg) (par r _ hr' h hh) p
    have hst' : s.1 ≠ t.1 := fun h => hst (Subtype.ext h)
    have caseS : p ∈ jointSpace 𝕂 T (ED.lam s.1) →
        T3 T 𝕂 g h p = ∑ s : Δ, simpleForm 𝕂 (AF s).ρ (AF s).nv g h p := by
      intro hp
      rw [Finset.sum_eq_single s (fun r _ hr => ?_) (by simp), sf_swap23, norm s g hg p hp h,
        hT.swap23 g h p, neg_neg]
      have hr' : r.1 ≠ s.1 := fun h => hr (Subtype.ext h)
      exact sf_zero13 _ _ (par r _ hr' g hg) (par r _ hr' p hp) h
    by_cases hsu : s.1 = u
    · subst hsu; exact caseS hp
    by_cases hp0 : p ∈ kerF 𝕂 T
    · exact caseS (ker_le_joint ED s.1 hp0)
    by_cases htu : t.1 = u
    · subst htu
      rw [Finset.sum_eq_single t (fun r _ hr => ?_) (by simp), sf_swap12, sf_swap23,
        norm t h hh p hp g, hT.swap12 h g p, hT.swap23 h p g]
      have hr' : r.1 ≠ t.1 := fun h => hr (Subtype.ext h)
      exact sf_zero23 _ _ (par r _ hr' h hh) (par r _ hr' p hp) g
    · rw [hcross s.1 s.2 t.1 t.2 u hst' hsu htu g hg h hh p hp hp0, eq_comm]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : r.1 = s.1
      · exact sf_zero23 _ _ (par r _ (hr ▸ hst') h hh) (par r _ (hr ▸ hsu) p hp) g
      · by_cases hr' : r.1 = t.1
        · exact sf_zero13 _ _ (par r _ hr g hg) (par r _ (hr' ▸ htu) p hp) h
        · exact sf_zero12 _ _ (par r _ hr g hg) (par r _ hr' h hh) p
  have step1 : ∀ s : Δ, ∀ g ∈ jointSpace 𝕂 T (ED.lam s.1), ∀ t : Δ,
      ∀ h ∈ jointSpace 𝕂 T (ED.lam t.1), E g h = 0 := by
    intro s g hg t h hh
    rw [← LinearMap.ker_eq_top, eq_top_iff, ← jointDecomp_of ED hpos.1 hpos.2.1 hpos.2.2]
    exact iSup_le fun u p hp => base s g hg t h hh u p hp
  have step2 : ∀ s : Δ, ∀ g ∈ jointSpace 𝕂 T (ED.lam s.1), Gsp ED Δ ≤ LinearMap.ker (E g) :=
    fun s g hg => iSup₂_le fun t ht h hh => step1 s g hg ⟨t, ht⟩ h hh
  intro g hg h hh p
  have step3 : Gsp ED Δ ≤ LinearMap.ker (E.flip h) := iSup₂_le fun s hs g hg =>
    step2 ⟨s, hs⟩ g hg hh
  have h1 : E g h = 0 := step3 hg
  have h2 := hE g h p
  rw [h1, LinearMap.zero_apply, eq_comm, sub_eq_zero, T3_eq_tauF] at h2
  exact h2

/-- `τ_z = Σ σ_s` on `G × G × D` for the conjugates of one active form -/
theorem conj_tau_eq_sum (hpos : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃) (hDx : PdExt Dx) (hcl : GalClosed ED Δ)
    (hd : ∀ s ∈ Δ, ED.d s ≠ 0) {s₀ : Fin ED.n} (AF₀ : ActiveForm ED Δ Dx s₀)
    (hcross : ∀ t ∈ Δ, ∀ u, s₀ ≠ t → s₀ ≠ u → t ≠ u → ∀ g ∈ jointSpace 𝕂 T (ED.lam s₀),
      ∀ h ∈ jointSpace 𝕂 T (ED.lam t), ∀ p ∈ jointSpace 𝕂 T (ED.lam u), tauF 𝕂 T g h p = 0)
    (σ : Δ → Gal m₁ m₂ m₃) (hσ : ∀ s : Δ, Conj ED (σ s) s₀ s.1) :
    ∀ g ∈ Gsp ED Δ, ∀ h ∈ Gsp ED Δ, ∀ p, tauF 𝕂 T g h p = ∑ s : Δ,
      simpleForm 𝕂 (AF₀.conj hDx hcl (σ s) (hσ s)).ρ (AF₀.conj hDx hcl (σ s) (hσ s)).nv g h p := by
  refine tau_eq_sum hpos hd (fun s => AF₀.conj hDx hcl (σ s) (hσ s)) ?_
  intro s hs t ht u hst hsu htu g hg h hh p hp hp0
  have hc := (hσ ⟨s, hs⟩).symm
  set τ := (σ ⟨s, hs⟩).symm
  obtain ⟨u', hu'⟩ := exists_conj τ u hp hp0
  obtain ⟨z, hz, hz0, -⟩ := exists_eigenvector (hd t ht) (xF 𝕂 T) (xF_mem_ker (T := T))
  obtain ⟨t', ht'⟩ := exists_conj τ t hz hz0
  have h1 := hcross t' (hcl τ t t' ht ht') u' (fun e => hst ((e ▸ hc).inj ht'))
    (fun e => hsu ((e ▸ hc).inj hu')) (fun e => htu ((e ▸ ht').inj hu'))
    _ (hc.joint hg) _ (ht'.joint hh) _ (hu'.joint hp)
  rw [tau_act] at h1
  rw [T3_eq_tauF]
  exact (map_eq_zero τ).1 h1

/-- **B4.3** from the distinguished plane `s₀` -/
theorem activeLeaves_of (hpos : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃) (hDx : PdExt Dx) (hcl : GalClosed ED Δ)
    (horb : ED.IsOrbit ↑Δ) (hd : ∀ s ∈ Δ, ED.d s ≠ 0) {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ)
    (AF₀ : ActiveForm ED Δ Dx s₀)
    (hcross : ∀ t ∈ Δ, ∀ u, s₀ ≠ t → s₀ ≠ u → t ≠ u → ∀ g ∈ jointSpace 𝕂 T (ED.lam s₀),
      ∀ h ∈ jointSpace 𝕂 T (ED.lam t), ∀ p ∈ jointSpace 𝕂 T (ED.lam u), tauF 𝕂 T g h p = 0) :
    ∃ AF : ∀ s : Δ, ActiveForm ED Δ Dx s.1, ∀ g ∈ Gsp ED Δ, ∀ h ∈ Gsp ED Δ, ∀ p,
      tauF 𝕂 T g h p = ∑ s : Δ, simpleForm 𝕂 (AF s).ρ (AF s).nv g h p := by
  have hσ : ∀ s : Δ, ∃ σ, Conj ED σ s₀ s.1 := fun s => conj_of_orbit horb hs₀ s.2
  choose σ hσ using hσ
  exact ⟨_, conj_tau_eq_sum hpos hDx hcl hd AF₀ hcross σ hσ⟩


/-! ### Assembly from the distinguished plane -/


theorem Sval_conj (σ : Gal m₁ m₂ m₃) (ρ : 𝕂) (nv : Fin 3 → Idx m₁ m₂ m₃ → 𝕂) :
    Sval 𝕂 T (σ ρ) (fun i => act σ (nv i)) = σ (Sval 𝕂 T ρ nv) := by
  have hx : ∀ a, σ (xF 𝕂 T a) = xF 𝕂 T a := fun a => σ.commutes _
  simp only [Sval, map_mul, map_prod, map_sum, act, hx]

theorem alphaLog_conj (σ : Gal m₁ m₂ m₃) (nv : Fin 3 → Idx m₁ m₂ m₃ → 𝕂) (i : Fin 3)
    (a : Idx m₁ m₂ m₃) :
    alphaLog 𝕂 T (fun i => act σ (nv i)) i a = σ (alphaLog 𝕂 T nv i a) := by
  have hx : ∀ a, σ (xF 𝕂 T a) = xF 𝕂 T a := fun a => σ.commutes _
  simp only [alphaLog, map_div₀, map_mul, map_sum, act, hx]

/-- `α_i = d_i log S` -/
def LogEq {s : Fin ED.n} (AF : ActiveForm ED Δ Dx s) : Prop :=
  ∀ i a, listOf a = i → alphaLog 𝕂 T AF.nv i a * Sval 𝕂 T AF.ρ AF.nv = Dx a (Sval 𝕂 T AF.ρ AF.nv)

variable (hDx : PdExt Dx) (hcl : GalClosed ED Δ) {s t : Fin ED.n} (AF : ActiveForm ED Δ Dx s)
  (σ : Gal m₁ m₂ m₃) (h : Conj ED σ s t)

theorem conj_S_ne (hS : Sval 𝕂 T AF.ρ AF.nv ≠ 0) :
    Sval 𝕂 T (AF.conj hDx hcl σ h).ρ (AF.conj hDx hcl σ h).nv ≠ 0 := by
  show Sval 𝕂 T (σ AF.ρ) (fun i => act σ (AF.nv i)) ≠ 0
  rw [Sval_conj]; exact (map_ne_zero σ).2 hS

theorem conj_logEq (hlog : LogEq AF) : LogEq (AF.conj hDx hcl σ h) := by
  intro i a ha
  show alphaLog 𝕂 T (fun i => act σ (AF.nv i)) i a * Sval 𝕂 T (σ AF.ρ) (fun i => act σ (AF.nv i)) =
    Dx a (Sval 𝕂 T (σ AF.ρ) (fun i => act σ (AF.nv i)))
  rw [Sval_conj, alphaLog_conj, pd_galois hDx, ← hlog i a ha, map_mul]

theorem conj_submersive (hsub : Submersive AF) : Submersive (AF.conj hDx hcl σ h) := by
  intro w hw i b
  have e : ∀ i b, ∑ a, Dx b ((AF.conj hDx hcl σ h).nv i a) * w i a =
      σ (∑ a, Dx b (AF.nv i a) * act σ.symm (w i) a) := by
    intro i b
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    show Dx b (σ (AF.nv i a)) * w i a = _
    rw [pd_galois hDx, map_mul, act, AlgEquiv.apply_symm_apply]
  rw [e, hsub (fun i => act σ.symm (w i)) (fun b => ?_) i b, map_zero]
  have h1 := hw b
  simp only [e, ← map_sum] at h1
  exact (map_eq_zero σ).1 h1

/-- **the chart input** for the distinguished active eigenform `s₀` (activeleaves.md l.27–112, 125–137;
activelog.md l.42–64; activepotential.md l.32–55) -/
structure Distinguished (ED : EigenData T) (Δ : Finset (Fin ED.n))
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (s₀ : Fin ED.n) where
  /-- normalized conormals and `ρ`, with `σ = τ_z` on `K × K × D`, constant along `G` -/
  AF : ActiveForm ED Δ Dx s₀
  S_ne : Sval (Kbar m₁ m₂ m₃) T AF.ρ AF.nv ≠ 0
  /-- `α_i = d_i log S` -/
  logEq : LogEq AF
  /-- the conormal map is a submersion onto the product -/
  submersive : Submersive AF
  /-- the other weight spaces of the graph operators are orthogonal for `A_v`, `v ∈ K` -/
  cross : ∀ t ∈ Δ, ∀ u, s₀ ≠ t → s₀ ≠ u → t ≠ u →
    ∀ g ∈ jointSpace (Kbar m₁ m₂ m₃) T (ED.lam s₀), ∀ h ∈ jointSpace (Kbar m₁ m₂ m₃) T (ED.lam t),
    ∀ p ∈ jointSpace (Kbar m₁ m₂ m₃) T (ED.lam u), tauF (Kbar m₁ m₂ m₃) T g h p = 0

/-- the conclusions of B4.4 and B4.6 for one active form -/
def Section4 {s : Fin ED.n} (AF : ActiveForm ED Δ Dx s) : Prop :=
  -- B4.4
  (let S := Sval 𝕂 T AF.ρ AF.nv
   let α := alphaLog 𝕂 T AF.nv
   S ≠ 0 ∧ (∀ i a, listOf a = i → α i a * S = Dx a S) ∧
   (∀ i v, ∀ g ∈ Gsp ED Δ,
     ∑ a, dDir Dx v (α i a) * g a + (∑ a, α i a * v a) * (∑ a, α i a * g a) = 0) ∧
   (∀ i, ∀ g ∈ kerF 𝕂 T, ∑ a, α i a * g a = ED.lam s g)) ∧
  -- B4.6
  ((∀ g ∈ Gsp ED Δ, ∀ i, listPart i g ∈ potKer AF i) ∧
   (∀ d, (dDir Dx d AF.ρ = 0 ∧ ∀ i a, dDir Dx d (AF.nv i a) = 0) ↔
     ∀ i, listPart i d ∈ potKer AF i) ∧
   ∀ i, ∃ L : Submodule 𝕂 (Idx m₁ m₂ m₃ → 𝕂), (L : Set (Idx m₁ m₂ m₃ → 𝕂)) = potKer AF i ∧
     finrank 𝕂 L + (Matrix.of fun a b : Idx m₁ m₂ m₃ => Dx b (AF.nv i a)).rank =
       (Finset.univ.filter fun a : Idx m₁ m₂ m₃ => listOf a = i).card)

/-- **B4.3, B4.4, B4.6** for all `s ∈ Δ` -/
theorem section4_of (hpos : 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃) (hDx : PdExt Dx) (hcl : GalClosed ED Δ)
    (horb : ED.IsOrbit ↑Δ) (hd : ∀ s ∈ Δ, ED.d s ≠ 0) {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ)
    (D₀ : Distinguished ED Δ Dx s₀) :
    ∃ AF : ∀ s : Δ, ActiveForm ED Δ Dx s.1, (∀ s, Section4 (AF s)) ∧
      ∀ g ∈ Gsp ED Δ, ∀ h ∈ Gsp ED Δ, ∀ p,
        tauF 𝕂 T g h p = ∑ s : Δ, simpleForm 𝕂 (AF s).ρ (AF s).nv g h p := by
  have hσ : ∀ s : Δ, ∃ σ, Conj ED σ s₀ s.1 := fun s => conj_of_orbit horb hs₀ s.2
  choose σ hσ using hσ
  refine ⟨fun s => D₀.AF.conj hDx hcl (σ s) (hσ s), fun s => ?_,
    conj_tau_eq_sum hpos hDx hcl hd D₀.AF D₀.cross σ hσ⟩
  have hS := conj_S_ne hDx hcl D₀.AF (σ s) (hσ s) D₀.S_ne
  have hL := conj_logEq hDx hcl D₀.AF (σ s) (hσ s) D₀.logEq
  have hsub := conj_submersive hDx hcl D₀.AF (σ s) (hσ s) D₀.submersive
  exact ⟨logEquations_of hDx _ (hd s.1 s.2) hS hL hsub, dualPotential_of hDx _ hS hL hsub⟩

/-- the same for the active orbit of B3.17 -/
theorem section4_of_active (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (hΔ : IsPositiveActive MM S3 ED Δ)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
    {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ) (D₀ : Distinguished ED Δ Dx s₀) :
    ∃ AF : ∀ s : Δ, ActiveForm ED Δ Dx s.1, (∀ s, Section4 (AF s)) ∧
      ∀ g ∈ Gsp ED Δ, ∀ h ∈ Gsp ED Δ, ∀ p,
        tauF 𝕂 MM.T g h p = ∑ s : Δ, simpleForm 𝕂 (AF s).ρ (AF s).nv g h p := by
  obtain ⟨_, _, q₀, Q₀, η, _, hq₀, horb, hd, hQ⟩ := id hΔ
  let Q := q₀ * (Q₀ + 1)
  have hQpos : 0 < Q := Nat.mul_pos hq₀ (Nat.succ_pos _)
  have hQQ : Q₀ ≤ Q := (Nat.le_succ Q₀).trans (Nat.le_mul_of_pos_left _ hq₀)
  have hadm : Admissible q₀ Q := ⟨hQpos, Dvd.intro _ rfl⟩
  have : NeZero Q := ⟨hQpos.ne'⟩
  obtain ⟨_, _, _, _, h𝒰, hact, _⟩ := hQ Q hQQ hadm
  exact section4_of ⟨MM.minimal.1, MM.minimal.2.1, MM.minimal.2.2.1⟩ hDx (galClosed_active h𝒰 hact)
    horb (fun s hs => by rw [hd s hs]; exact one_ne_zero) hs₀ D₀


/-! ### The corrected statement of `activeLeaves` -/


/-- **B4.3**, corrected: active forms for `s ∈ Δ`, and `τ_z = Σ_{s∈Δ} σ_s` on `G × G × D` -/
def ActiveLeavesStmt (MM : MatchedMinimum m₁ m₂ m₃) (ED : EigenData MM.T) (Δ : Finset (Fin ED.n))
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) : Prop :=
  ∃ AF : ∀ s : Δ, ActiveForm ED Δ Dx s.1, ∀ g ∈ Gsp ED Δ, ∀ h ∈ Gsp ED Δ, ∀ p,
    tauF (Kbar m₁ m₂ m₃) MM.T g h p =
      ∑ s : Δ, simpleForm (Kbar m₁ m₂ m₃) (AF s).ρ (AF s).nv g h p

theorem activeLeaves_corrected (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (Δ : Finset (Fin ED.n)) (hΔ : IsPositiveActive MM S3 ED Δ)
    (Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)) (hDx : PdExt Dx)
    {s₀ : Fin ED.n} (hs₀ : s₀ ∈ Δ) (D₀ : Distinguished ED Δ Dx s₀) :
    ActiveLeavesStmt MM ED Δ Dx := by
  obtain ⟨_, _, q₀, Q₀, η, _, hq₀, horb, hd, hQ⟩ := id hΔ
  let Q := q₀ * (Q₀ + 1)
  have hQpos : 0 < Q := Nat.mul_pos hq₀ (Nat.succ_pos _)
  have hQQ : Q₀ ≤ Q := (Nat.le_succ Q₀).trans (Nat.le_mul_of_pos_left _ hq₀)
  have hadm : Admissible q₀ Q := ⟨hQpos, Dvd.intro _ rfl⟩
  have : NeZero Q := ⟨hQpos.ne'⟩
  obtain ⟨_, _, _, _, h𝒰, hact, _⟩ := hQ Q hQQ hadm
  have key := activeLeaves_of ⟨MM.minimal.1, MM.minimal.2.1, MM.minimal.2.2.1⟩ hDx
    (galClosed_active h𝒰 hact) horb (fun s hs => by rw [hd s hs]; exact one_ne_zero) hs₀ D₀.AF D₀.cross
  obtain ⟨AF, hAF⟩ := key
  exact ⟨AF, hAF⟩

end S45

end Circle
