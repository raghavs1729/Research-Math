import P.S45.Chart4BridgeSub

/-!
# S45/Chart4BridgeLog — the chart input (L) over `K̄` from its pointwise form

`PtLog V Kp`: for every holomorphic family `ν_q` of normal forms on `V`, at every `p ∈ V` the `x_a`-derivative of
`ν_i` kills `Kp ∩ ker ν_i` (`lem:w2-log`, first paragraph, with `lem:w2-central` (d) = outline B3.7 (3):
`Θ_i(v_j*, D) = 0` for `j ≠ i` and any lifts, and the graph point `y ∈ H₀`).

`distLog_of_spec`: with a spanning family `b` of `K_{s₀}` whose values span `Kp`, derivative compatibility for the
entries of `N.ν`, and `PtLog`, the input `DistLog N Dx` holds over `K̄`. Proof: on `K_{s₀}` the functional
`L = (∂_a ν_i)` is proportional to `ν_i` (all `2 × 2` minors of `(ν_i(b_k), L(b_k))_k` vanish: identities that hold
at every point by `PtLog`); both identities of `DistLog` follow, the second because `x ∈ K_{s₀}`.
-/

open Matrix MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

/-- **the pointwise form of (L)** -/
def PtLog (T : Trio m₁ m₂ m₃) (e : Fin 3 → Idx m₁ m₂ m₃) (V : Set (ZX m₁ m₂ m₃ → ℂ))
    (Kp : (ZX m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) : Prop :=
  ∀ (νf : (ZX m₁ m₂ m₃ → ℂ) → Fin 3 → Idx m₁ m₂ m₃ → ℂ),
    (∀ i a, DifferentiableOn ℂ (fun q => νf q i a) V) →
    (∀ q ∈ V, ∃ ρ, PtNormal T e (q none) (fun a => q (some a)) (Kp q) ρ (νf q)) →
    ∀ p ∈ V, ∀ (a : Idx m₁ m₂ m₃) (i : Fin 3), ∀ h ∈ Kp p, nvecC (νf p) h i = 0 →
      ∑ c, pdx a (fun q => νf q i c) p * h c = 0

/-- `Kp q` as a function of all points (`⊥` off `V`) -/
def Spec.KptF {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f) {r : ℕ}
    (b : Fin r → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hb : ∀ j a, b j a ∈ specAlg f) :
    (ZX m₁ m₂ m₃ → ℂ) → Submodule ℂ (Idx m₁ m₂ m₃ → ℂ) := fun q => by
  classical exact if hq : q ∈ Sp.V then Sp.Kpt b hb hq else ⊥

theorem Spec.KptF_eq {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f) {r : ℕ}
    (b : Fin r → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) (hb : ∀ j a, b j a ∈ specAlg f) {q : ZX m₁ m₂ m₃ → ℂ}
    (hq : q ∈ Sp.V) : Sp.KptF b hb q = Sp.Kpt b hb hq := by
  simp only [Spec.KptF, hq, dif_pos]

set_option maxHeartbeats 800000 in
/-- **(L) over `K̄` from `PtLog` at the points of a specialization** -/
theorem distLog_of_spec {ED : EigenData T} {s₀ : Fin ED.n} (N : DistNormal ED s₀)
    {Dx : Idx m₁ m₂ m₃ → Derivation ℂ (Kbar m₁ m₂ m₃) (Kbar m₁ m₂ m₃)}
    {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (Sp : Spec f) {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃)
    (hb : ∀ j a, b j a ∈ specAlg f)
    (hbsp : jointSpace (Kbar m₁ m₂ m₃) T (ED.lam s₀) ≤ Submodule.span (Kbar m₁ m₂ m₃) (Set.range b))
    (hν : ∀ i a, N.ν i a ∈ specAlg f) (hdν : ∀ a i c, Dx a (N.ν i c) ∈ specAlg f)
    (hfn : ∀ i a, DifferentiableOn ℂ (Sp.fn (N.ν i a) (hν i a)) Sp.V)
    (hD : ∀ p (hp : p ∈ Sp.V) a i c, pdx a (Sp.fn (N.ν i c) (hν i c)) p = Sp.val hp (Dx a (N.ν i c)) (hdν a i c))
    (hN : ∀ q (hq : q ∈ Sp.V), ∃ ρ, PtNormal T N.e (q none) (fun a => q (some a)) (Sp.Kpt b hb hq) ρ
      (fun i a => Sp.val hq (N.ν i a) (hν i a)))
    (hPt : PtLog T N.e Sp.V (Sp.KptF b hb)) : DistLog N Dx := by
  classical
  set νf : (ZX m₁ m₂ m₃ → ℂ) → Fin 3 → Idx m₁ m₂ m₃ → ℂ := fun q i a => Sp.fn (N.ν i a) (hν i a) q
  have hνf : ∀ q (hq : q ∈ Sp.V), νf q = fun i a => Sp.val hq (N.ν i a) (hν i a) := fun q hq => by
    funext i a; simp only [νf, Spec.fn, hq, dif_pos]
  have hKp : ∀ q (hq : q ∈ Sp.V), Sp.KptF b hb q = Sp.Kpt b hb hq := fun q hq => Sp.KptF_eq b hb hq
  have H := hPt νf (fun i a => hfn i a) (fun q hq => by rw [hνf q hq, hKp q hq]; exact hN q hq)
  -- the functional `L = ∂_a ν_i` and its values
  set L : Idx m₁ m₂ m₃ → Fin 3 → (Idx m₁ m₂ m₃ → Kbar m₁ m₂ m₃) → Kbar m₁ m₂ m₃ :=
    fun a i h => ∑ c, Dx a (N.ν i c) * h c
  have hLm : ∀ a i j, L a i (b j) ∈ specAlg f := fun a i j =>
    Subalgebra.sum_mem _ fun c _ => mul_mem (hdν a i c) (hb j c)
  have hnm : ∀ i j, nvec N.ν (b j) i ∈ specAlg f := fun i j => nvec_mem hν (hb j) i
  -- step 1: the minors vanish
  have hminor : ∀ a i j l, nvec N.ν (b j) i * L a i (b l) - nvec N.ν (b l) i * L a i (b j) = 0 := by
    intro a i j l
    refine Sp.eq_zero_of_val _ (sub_mem (mul_mem (hnm i j) (hLm a i l)) (mul_mem (hnm i l) (hLm a i j)))
      fun p hp => ?_
    rw [Sp.val_sub hp _ _ (mul_mem (hnm i j) (hLm a i l)) (mul_mem (hnm i l) (hLm a i j)),
      Sp.val_mul hp _ _ (hnm i j) (hLm a i l), Sp.val_mul hp _ _ (hnm i l) (hLm a i j)]
    have hvL : ∀ j', Sp.val hp (L a i (b j')) (hLm a i j') =
        ∑ c, pdx a (fun q => νf q i c) p * Sp.valV hp (b j') (hb j') c := fun j' => by
      rw [Sp.val_sum hp _ _ (fun c => mul_mem (hdν a i c) (hb j' c))]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Sp.val_mul hp _ _ (hdν a i c) (hb j' c), ← hD p hp a i c]
      rfl
    have hvn : ∀ j', Sp.val hp (nvec N.ν (b j') i) (hnm i j') =
        nvecC (νf p) (Sp.valV hp (b j') (hb j')) i := fun j' => by
      rw [Sp.val_nvec hp hν (hb j') i, hνf p hp]
    rw [hvL, hvL, hvn, hvn]
    -- apply `PtLog` to the combination `ν_i(u_j) u_l − ν_i(u_l) u_j`
    set uj := Sp.valV hp (b j) (hb j)
    set ul := Sp.valV hp (b l) (hb l)
    set h := nvecC (νf p) uj i • ul - nvecC (νf p) ul i • uj
    have hh : h ∈ Sp.KptF b hb p := by
      rw [hKp p hp]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    have hνh : nvecC (νf p) h i = 0 := by
      have e : nvecC (νf p) h i = nvecC (νf p) uj i * nvecC (νf p) ul i -
          nvecC (νf p) ul i * nvecC (νf p) uj i := by
        rw [show nvecC (νf p) h i = ∑ c, νf p i c * h c from rfl]
        simp only [h, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
        rw [show nvecC (νf p) ul i = ∑ c, νf p i c * ul c from rfl,
          show nvecC (νf p) uj i = ∑ c, νf p i c * uj c from rfl, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun c _ => by ring
      rw [e]; ring
    have := H p hp a i h hh hνh
    simp only [h, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib] at this
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [← this]
    congr 1 <;> exact Finset.sum_congr rfl fun c _ => by ring
  -- step 2: proportionality on `K_{s₀}`
  have hprop : ∀ a i, ∃ cL : Kbar m₁ m₂ m₃, ∀ h ∈ jointSpace (Kbar m₁ m₂ m₃) T (ED.lam s₀),
      L a i h = nvec N.ν h i * cL := by
    intro a i
    obtain ⟨h₁, hh₁, hνh₁⟩ := N.onto i
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun (Kbar m₁ m₂ m₃)).1 (hbsp hh₁)
    have hex : ∃ j₀, nvec N.ν (b j₀) i ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      have h1 : nvec N.ν h₁ i = 1 := by rw [hνh₁]; simp
      rw [← hβ] at h1
      simp only [nvec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at h1 hcon
      rw [Finset.sum_comm] at h1
      have : ∑ y, ∑ x, N.ν i x * (β y * b y x) = 0 := Finset.sum_eq_zero fun y _ => by
        rw [show ∑ x, N.ν i x * (β y * b y x) = β y * ∑ x, N.ν i x * b y x by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring, hcon y, mul_zero]
      rw [this] at h1
      exact zero_ne_one h1
    obtain ⟨j₀, hj₀⟩ := hex
    refine ⟨L a i (b j₀) / nvec N.ν (b j₀) i, fun h hh => ?_⟩
    obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun (Kbar m₁ m₂ m₃)).1 (hbsp hh)
    rw [← hγ]
    have hLsum : L a i (∑ l, γ l • b l) = ∑ l, γ l * L a i (b l) := by
      simp only [L, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => by ring
    have hnsum : nvec N.ν (∑ l, γ l • b l) i = ∑ l, γ l * nvec N.ν (b l) i := by
      simp only [nvec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => by ring
    rw [hLsum, hnsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hm := hminor a i j₀ l
    field_simp
    linear_combination (γ l) * hm
  -- the lifts
  choose hv hvK hνv using N.onto
  refine ⟨hv, hvK, hνv, fun a i j hij => ?_, fun a i => ?_⟩
  · obtain ⟨cL, hcL⟩ := hprop a i
    show L a i (hv j) = 0
    rw [hcL _ (hvK j), hνv j, Pi.single_eq_of_ne hij, zero_mul]
  · obtain ⟨cL, hcL⟩ := hprop a i
    have hmem : xF (Kbar m₁ m₂ m₃) T - ∑ j, nvec N.ν (xF (Kbar m₁ m₂ m₃) T) j • hv j ∈
        jointSpace (Kbar m₁ m₂ m₃) T (ED.lam s₀) :=
      Submodule.sub_mem _ (x_mem_K s₀) (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hvK j))
    show L a i _ = 0
    rw [hcL _ hmem]
    have : nvec N.ν (xF (Kbar m₁ m₂ m₃) T - ∑ j, nvec N.ν (xF (Kbar m₁ m₂ m₃) T) j • hv j) i = 0 := by
      have e1 : nvec N.ν (xF (Kbar m₁ m₂ m₃) T - ∑ j, nvec N.ν (xF (Kbar m₁ m₂ m₃) T) j • hv j) =
          nvec N.ν (xF (Kbar m₁ m₂ m₃) T) - ∑ j, nvec N.ν (xF (Kbar m₁ m₂ m₃) T) j • nvec N.ν (hv j) := by
        funext i'
        simp only [nvec, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
          Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => by ring
      rw [e1]
      simp only [hνv, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
      rw [Finset.sum_ite_eq]; simp
    rw [this, zero_mul]

end S45

end Circle
