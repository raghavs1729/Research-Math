import P.S45.ChartOneEnd
import P.S45.ChartOneUniq
import P.S45.Chart4BridgeN

/-!
# S45/ChartOneVal — values under one branch homomorphism, and the normal form at a curve point

For a `ℂ`-algebra map `φ : specAlg f → ℂ` sending the coordinates to a point `p` (one member of a `CurveHom`):
values of sums, products, inverses, powers of `z`, of `τ_z`, `ν(h)`, `S` and `U⁻¹` (as `Spec.val_*` in `Chart4Spec`,
`Chart4Bridge`, for a single homomorphism). `pt_normal_of_hom`: the values `ρ' = φ(ρ)`, `ν' = φ(ν)` of a
`DistNormal` satisfy `τ_p(h, l, q) = ρ' (ν'h × ν'l)·ν'q` for `h, l` in the span of the values of a family `b ⊆ K_{s₀}`.
-/

open MvPolynomial

noncomputable section

namespace Circle

namespace S45

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃}

local notation "𝕂" => Kbar m₁ m₂ m₃

section PV

variable {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃} (φ : specAlg f →ₐ[ℂ] ℂ) {p : ZX m₁ m₂ m₃ → ℂ}
  (hφ : ∀ o, φ ⟨gco o, gco_mem f o⟩ = p o)

/-- the value of an element of `specAlg f` -/
def pv (r : Kbar m₁ m₂ m₃) (hr : r ∈ specAlg f) : ℂ := φ ⟨r, hr⟩

theorem pv_congr {r s : 𝕂} (h : r = s) (hr : r ∈ specAlg f) (hs : s ∈ specAlg f) : pv φ r hr = pv φ s hs := by
  subst h; rfl

theorem pv_add (r s : 𝕂) (hr : r ∈ specAlg f) (hs : s ∈ specAlg f) :
    pv φ (r + s) (add_mem hr hs) = pv φ r hr + pv φ s hs := by
  rw [pv, pv, pv, ← map_add]; rfl

theorem pv_mul (r s : 𝕂) (hr : r ∈ specAlg f) (hs : s ∈ specAlg f) :
    pv φ (r * s) (mul_mem hr hs) = pv φ r hr * pv φ s hs := by
  rw [pv, pv, pv, ← map_mul]; rfl

theorem pv_neg (r : 𝕂) (hr : r ∈ specAlg f) : pv φ (-r) (neg_mem hr) = -pv φ r hr := by
  rw [pv, pv, ← map_neg]; rfl

theorem pv_one : pv φ 1 (one_mem _) = 1 := by rw [pv, ← map_one φ]; rfl

theorem pv_zero : pv φ 0 (zero_mem _) = 0 := by rw [pv, ← map_zero φ]; rfl

theorem pv_algebraMap (c : ℂ) : pv φ (algebraMap ℂ 𝕂 c) (Subalgebra.algebraMap_mem _ c) = c := by
  have := AlgHom.commutes φ c
  rw [pv]; convert this using 2
  exact Subtype.ext rfl

theorem pv_sum {ι : Type*} (t : Finset ι) (r : ι → 𝕂) (hr : ∀ i, r i ∈ specAlg f) :
    pv φ (∑ i ∈ t, r i) (Subalgebra.sum_mem _ fun i _ => hr i) = ∑ i ∈ t, pv φ (r i) (hr i) := by
  have : (⟨∑ i ∈ t, r i, Subalgebra.sum_mem _ fun i _ => hr i⟩ : specAlg f) = ∑ i ∈ t, ⟨r i, hr i⟩ := by
    apply Subtype.ext; simp
  rw [pv, this, map_sum]; rfl

theorem pv_prod {ι : Type*} (t : Finset ι) (r : ι → 𝕂) (hr : ∀ i, r i ∈ specAlg f) :
    pv φ (∏ i ∈ t, r i) (Subalgebra.prod_mem _ fun i _ => hr i) = ∏ i ∈ t, pv φ (r i) (hr i) := by
  have : (⟨∏ i ∈ t, r i, Subalgebra.prod_mem _ fun i _ => hr i⟩ : specAlg f) = ∏ i ∈ t, ⟨r i, hr i⟩ := by
    apply Subtype.ext; simp
  rw [pv, this, map_prod]; rfl

theorem pv_pow (r : 𝕂) (hr : r ∈ specAlg f) (n : ℕ) : pv φ (r ^ n) (pow_mem hr n) = pv φ r hr ^ n := by
  rw [pv, pv, ← map_pow]; rfl

theorem pv_inv (r : 𝕂) (hr : r ∈ specAlg f) (hr0 : r ≠ 0) (hri : r⁻¹ ∈ specAlg f) :
    pv φ r⁻¹ hri = (pv φ r hr)⁻¹ := by
  have h := pv_mul φ r r⁻¹ hr hri
  rw [pv_congr φ (mul_inv_cancel₀ hr0) _ (one_mem _), pv_one] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

include hφ

theorem pv_gco (o : ZX m₁ m₂ m₃) (h : gco o ∈ specAlg f) : pv φ (gco o) h = p o := hφ o

theorem pv_zpow (o : ZX m₁ m₂ m₃) (hi : (gco o)⁻¹ ∈ specAlg f) (n : ℤ) :
    pv φ (gco o ^ n) (zpow_mem o hi n) = p o ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simp only [zpow_natCast]
    rw [pv_congr φ rfl _ (pow_mem (gco_mem f o) m), pv_pow φ _ (gco_mem f o), pv_gco φ hφ]
  · have e : gco o ^ (-(m : ℤ)) = (gco o)⁻¹ ^ m := by rw [_root_.zpow_neg, zpow_natCast, inv_pow]
    rw [pv_congr φ e _ (pow_mem hi m), pv_pow φ _ hi, pv_inv φ _ (gco_mem f o) (gco_ne_zero o) hi,
      pv_gco φ hφ, _root_.zpow_neg, zpow_natCast, inv_pow]

omit hφ in
theorem pv_altExtend {g : Fin m₁ → Fin m₂ → Fin m₃ → 𝕂} (hg : ∀ i j l, g i j l ∈ specAlg f)
    (a b c : Idx m₁ m₂ m₃) : pv φ (altExtend g a b c) (altExtend_mem hg a b c) =
      altExtend (fun i j l => pv φ (g i j l) (hg i j l)) a b c := by
  rcases a with a | a | a <;> rcases b with b | b | b <;> rcases c with c | c | c
  all_goals first | exact pv_zero φ | rfl | exact pv_neg φ _ (hg _ _ _)

theorem pv_tauZ (hi : (zF 𝕂 T)⁻¹ ∈ specAlg f) (a b c : Idx m₁ m₂ m₃) :
    pv φ (T.tauZ (zF 𝕂 T) a b c) (tauZ_mem hi a b c) = T.tauZ (p none) a b c := by
  have := pv_altExtend φ (fun i j l => zpow_mem none hi (-(T.K i j l))) a b c
  refine this.trans ?_
  unfold Trio.tauZ
  congr 1
  funext i j l
  exact pv_zpow φ hφ none hi _

/-- values of a vector -/
def pvV (v : Idx m₁ m₂ m₃ → 𝕂) (hv : ∀ a, v a ∈ specAlg f) : Idx m₁ m₂ m₃ → ℂ := fun a => pv φ (v a) (hv a)

theorem pv_tauF (hi : (zF 𝕂 T)⁻¹ ∈ specAlg f) {a b c : Idx m₁ m₂ m₃ → 𝕂}
    (ha : ∀ i, a i ∈ specAlg f) (hb : ∀ i, b i ∈ specAlg f) (hc : ∀ i, c i ∈ specAlg f) :
    pv φ (tauF 𝕂 T a b c) (tauF_mem hi ha hb hc) =
      tauPt T (p none) (pvV φ a ha) (pvV φ b hb) (pvV φ c hc) := by
  unfold tauF tauPt
  rw [pv_sum φ]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [pv_sum φ]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [pv_sum φ]
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [pv_mul φ _ _ (mul_mem (mul_mem (ha i) (hb j)) (hc l)) (tauZ_mem hi i j l),
          pv_mul φ _ _ (mul_mem (ha i) (hb j)) (hc l), pv_mul φ _ _ (ha i) (hb j), pv_tauZ φ hφ hi]
        rfl
      · exact fun l => mul_mem (mul_mem (mul_mem (ha i) (hb j)) (hc l)) (tauZ_mem hi i j l)
    · exact fun j => Subalgebra.sum_mem _ fun l _ =>
        mul_mem (mul_mem (mul_mem (ha i) (hb j)) (hc l)) (tauZ_mem hi i j l)
  · exact fun i => Subalgebra.sum_mem _ fun j _ => Subalgebra.sum_mem _ fun l _ =>
      mul_mem (mul_mem (mul_mem (ha i) (hb j)) (hc l)) (tauZ_mem hi i j l)

omit hφ in
theorem pv_nvec {ν : Fin 3 → Idx m₁ m₂ m₃ → 𝕂} (hν : ∀ i a, ν i a ∈ specAlg f)
    {v : Idx m₁ m₂ m₃ → 𝕂} (hv : ∀ a, v a ∈ specAlg f) (i : Fin 3) :
    pv φ (nvec ν v i) (nvec_mem hν hv i) = nvecC (fun i a => pv φ (ν i a) (hν i a)) (pvV φ v hv) i := by
  unfold nvec nvecC
  rw [pv_sum φ _ _ (fun a => mul_mem (hν i a) (hv a))]
  exact Finset.sum_congr rfl fun a _ => pv_mul φ _ _ (hν i a) (hv a)

omit hφ in
theorem pv_trip {u w y : Fin 3 → 𝕂} (hu : ∀ i, u i ∈ specAlg f) (hw : ∀ i, w i ∈ specAlg f)
    (hy : ∀ i, y i ∈ specAlg f) :
    pv φ (trip u w y) (trip_mem hu hw hy) =
      trip (fun i => pv φ (u i) (hu i)) (fun i => pv φ (w i) (hw i)) (fun i => pv φ (y i) (hy i)) := by
  have := map_trip φ.toRingHom (fun i => (⟨u i, hu i⟩ : specAlg f)) (fun i => ⟨w i, hw i⟩)
    (fun i => ⟨y i, hy i⟩)
  have e : (⟨trip u w y, trip_mem hu hw hy⟩ : specAlg f) =
      trip (fun i => (⟨u i, hu i⟩ : specAlg f)) (fun i => ⟨w i, hw i⟩) (fun i => ⟨y i, hy i⟩) := by
    apply Subtype.ext; simp [trip]
  rw [pv, e]
  exact this

theorem pvV_xF : pvV φ (xF 𝕂 T) (fun a => xF_mem (T := T) a) = fun a => p (some a) := by
  funext a; exact hφ (some a)

end PV

/-! ### the normal form at the point of a branch homomorphism -/

section Pt

variable {ED : EigenData T} {s₀ : Fin ED.n} (N : DistNormal ED s₀) {k : ℕ} {f : Fin k → Kbar m₁ m₂ m₃}
  (φ : specAlg f →ₐ[ℂ] ℂ) {p : ZX m₁ m₂ m₃ → ℂ} (hφ : ∀ o, φ ⟨gco o, gco_mem f o⟩ = p o)
  (hρ : N.ρ ∈ specAlg f) (hν : ∀ i a, N.ν i a ∈ specAlg f)

/-- the values of `ν` -/
def nuV : Fin 3 → Idx m₁ m₂ m₃ → ℂ := fun i a => pv φ (N.ν i a) (hν i a)

theorem algebraMap_mem' (q : Idx m₁ m₂ m₃ → ℂ) (a : Idx m₁ m₂ m₃) :
    (fun a => algebraMap ℂ 𝕂 (q a)) a ∈ specAlg f := Subalgebra.algebraMap_mem _ _

include hφ in
/-- **the identity `τ_p = ρ' (ν' · × ν' ·)·ν' ·` on the span of the values of `b`** -/
theorem pt_normal_of_hom (hzi : (zF (Kbar m₁ m₂ m₃) T)⁻¹ ∈ specAlg f) {r : ℕ} (b : Fin r → Idx m₁ m₂ m₃ → 𝕂) (hb : ∀ j a, b j a ∈ specAlg f)
    (hbK : ∀ j, b j ∈ jointSpace 𝕂 T (ED.lam s₀)) {h l : Idx m₁ m₂ m₃ → ℂ}
    (hh : h ∈ Submodule.span ℂ (Set.range fun j => pvV φ (b j) (hb j)))
    (hl : l ∈ Submodule.span ℂ (Set.range fun j => pvV φ (b j) (hb j))) (q : Idx m₁ m₂ m₃ → ℂ) :
    tauPt T (p none) h l q = pv φ N.ρ hρ * trip (nvecC (nuV N φ hν) h) (nvecC (nuV N φ hν) l)
      (nvecC (nuV N φ hν) q) := by
  set ρ' := pv φ N.ρ hρ
  set B := tauPtL T (p none) q - ρ' • tripL (nuV N φ hν) (nvecC (nuV N φ hν) q)
  have hB : ∀ j j', B (pvV φ (b j) (hb j)) (pvV φ (b j') (hb j')) = 0 := by
    intro j j'
    set qq : Idx m₁ m₂ m₃ → 𝕂 := fun a => algebraMap ℂ 𝕂 (q a)
    have hqq : ∀ a, qq a ∈ specAlg f := fun a => Subalgebra.algebraMap_mem _ _
    have hpq : pvV φ qq hqq = q := funext fun a => pv_algebraMap φ (q a)
    have hsf := N.sf (hbK j) (hbK j') qq
    rw [T3_eq_tauF, trip_eq] at hsf
    have h1 := pv_congr φ hsf (tauF_mem hzi (hb j) (hb j') hqq)
      (mul_mem hρ (trip_mem (nvec_mem hν (hb j)) (nvec_mem hν (hb j')) (nvec_mem hν hqq)))
    rw [pv_tauF (T := T) φ hφ hzi (hb j) (hb j') hqq, pv_mul φ _ _ hρ (trip_mem (nvec_mem hν (hb j)) (nvec_mem hν (hb j')) (nvec_mem hν hqq)), pv_trip φ (nvec_mem hν (hb j)) (nvec_mem hν (hb j')) (nvec_mem hν hqq), hpq] at h1
    have ev : ∀ (v : Idx m₁ m₂ m₃ → 𝕂) (hv : ∀ a, v a ∈ specAlg f),
        (fun i => pv φ (nvec N.ν v i) (nvec_mem hν hv i)) = nvecC (nuV N φ hν) (pvV φ v hv) :=
      fun v hv => funext fun i => pv_nvec φ hν hv i
    rw [ev _ (hb j), ev _ (hb j'), ev _ hqq, hpq] at h1
    show tauPt T (p none) _ _ q - ρ' * trip _ _ _ = 0
    rw [h1, sub_self]
  have := bilin_zero_of_gen (fun j => pvV φ (b j) (hb j)) B hB hh hl
  show tauPt T (p none) h l q = ρ' * _
  exact sub_eq_zero.1 this

end Pt

end S45

end Circle
