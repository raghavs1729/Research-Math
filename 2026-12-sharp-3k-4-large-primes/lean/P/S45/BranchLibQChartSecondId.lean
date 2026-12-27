import P.S45.BranchLibQBase
import P.S45.BranchLibQChartThird
import P.S3.ChartNilp

/-!
# B3.7 (3), second identity and nilpotency (w2-a6.tex Lemma `w2-central`(d), "Second identity")

At a good point with (2), lifts `v_j` and the first identity at all nearby points of `E` (in the form `NBKill`:
`Θ_i(g, ·) = 0` for `g ∈ K` with `ν_i g = 0`):
* `GoodPt.omega_BA`: `ω(B_i A_m z, p) = −ρ₀ D³G_i(w, π_i v_m, π_i p)` for `z = tg w`, `p ∈ T`, `m ≠ i`
  (differentiate `Θ_i(v_m(s), p) = 0` along `v + s w` with holomorphic kernel sections);
* `GoodPt.second_identity`: hence `B_i A_m` is `ω`-symmetric on `T`, so `[A_m, B_i] ≡ 0` modulo `K`;
* `GoodPt.nilpotent`: `B_i` is nilpotent modulo `K` (`commutator_nilpotent_mod`).
-/

open Matrix Module Circle Fuchs Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
  {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ}

/-- `projL` as a continuous linear map -/
def projLL (i : Fin 3) : (Idx m₁ m₂ m₃ → ℂ) →L[ℂ] (Idx m₁ m₂ m₃ → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := FocalChart.projL i, map_add' := projL_add i, map_smul' := fun c z => projL_smul i c z }

theorem projLL_apply (i : Fin 3) (z : Idx m₁ m₂ m₃ → ℂ) : projLL i z = FocalChart.projL i z := rfl

theorem hasDerivAt_projL {X : ℂ → Idx m₁ m₂ m₃ → ℂ} {X' : Idx m₁ m₂ m₃ → ℂ} (hX : HasDerivAt X X' 0) (i : Fin 3) :
    HasDerivAt (fun s => FocalChart.projL i (X s)) (FocalChart.projL i X') 0 :=
  (projLL i).hasFDerivAt.comp_hasDerivAt (0 : ℂ) hX

theorem hasDerivAt_nu_moving (hHol : HolFDeriv) (hG : IsFocalChart T Rsp G) (hvs : v ∈ slice G t)
    (w : Idx m₁ m₂ m₃ → ℂ) {X : ℂ → Idx m₁ m₂ m₃ → ℂ} {X' : Idx m₁ m₂ m₃ → ℂ} (hX : HasDerivAt X X' 0)
    (i : Fin 3) :
    HasDerivAt (fun s => G.nu t (v + s • w) (X s) i)
      (G.nu t v X' i + t * G.d2G t v i w (FocalChart.projL i (X 0))) 0 := by
  have hls : HasDerivAt (fun s => listSum i (X s)) (listSum i X') 0 :=
    (LinearMap.toContinuousLinearMap (listSum i : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] ℂ)).hasFDerivAt.comp_hasDerivAt
      (0 : ℂ) hX
  have hF := hasDerivAt_line_comp (differentiableAt_Fp hHol hG hvs i) w
  have hc := hF.clm_apply (hasDerivAt_projL hX i)
  have h : HasDerivAt (fun s => listSum i (X s) + t * -(Fp G t i (v + s • w) (FocalChart.projL i (X s)))) _ 0 :=
    hls.add (hc.neg.const_mul t)
  refine h.congr_deriv ?_
  simp only [zero_smul, add_zero, FocalChart.nu, FocalChart.dG, d2G_eq]
  show listSum i X' + t * -(fderiv ℂ (Fp G t i) v w (FocalChart.projL i (X 0)) + Fp G t i v (FocalChart.projL i X')) =
    listSum i X' + t * -(Fp G t i v (FocalChart.projL i X')) +
      t * -(fderiv ℂ (Fp G t i) v w (FocalChart.projL i (X 0)))
  ring

theorem hasDerivAt_d2_moving (hHol : HolFDeriv) (hG : IsFocalChart T Rsp G) (hvs : v ∈ slice G t)
    (w : Idx m₁ m₂ m₃ → ℂ) {X : ℂ → Idx m₁ m₂ m₃ → ℂ} {X' : Idx m₁ m₂ m₃ → ℂ} (hX : HasDerivAt X X' 0)
    (i : Fin 3) (p : Idx m₁ m₂ m₃ → ℂ) :
    HasDerivAt (fun s => G.d2G t (v + s • w) i (FocalChart.projL i (X s)) (FocalChart.projL i p))
      (D3 G t v i w (FocalChart.projL i (X 0)) (FocalChart.projL i p) +
        G.d2G t v i (FocalChart.projL i X') (FocalChart.projL i p)) 0 := by
  set r := FocalChart.projL i p
  have hexp : ∀ y q, G.d2G t y i q r = ∑ b, q b * G.d2G t y i (ev b) r := fun y q =>
    clm_eq_sum ((G.d2G t y i).flip r) q
  have hterm : ∀ b, HasDerivAt (fun s => FocalChart.projL i (X s) b * G.d2G t (v + s • w) i (ev b) r)
      (FocalChart.projL i X' b * G.d2G t v i (ev b) r + FocalChart.projL i (X 0) b * D3 G t v i w (ev b) r) 0 := by
    intro b
    have h1 : HasDerivAt (fun s => FocalChart.projL i (X s) b) (FocalChart.projL i X' b) 0 :=
      hasDerivAt_pi.1 (hasDerivAt_projL hX i) b
    have h2 : HasDerivAt (fun s : ℂ => G.d2G t (v + s • w) i (ev b) r) (D3 G t v i w (ev b) r) 0 := by
      rw [← D3_apply hHol hG hvs]
      exact hasDerivAt_line_comp (((differentiableAt_d2G hHol hG hvs i).clm_apply (differentiableAt_const _)).clm_apply
        (differentiableAt_const _)) w
    have h3 := h1.mul h2
    simp only [zero_smul, add_zero] at h3
    exact h3
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ => hterm b)
  rw [show (fun s => G.d2G t (v + s • w) i (FocalChart.projL i (X s)) r) =
      fun s => ∑ b, FocalChart.projL i (X s) b * G.d2G t (v + s • w) i (ev b) r from funext fun s => hexp _ _]
  refine hsum.congr_deriv ?_
  rw [Finset.sum_add_distrib, hexp v, add_comm]
  congr 1
  exact (clm_eq_sum ((D3 G t v i w).flip r) _).symm

theorem d2G_lin (t : ℂ) (y : Idx m₁ m₂ m₃ → ℂ) (i : Fin 3) (a b : ℂ) (x x' q : Idx m₁ m₂ m₃ → ℂ) :
    G.d2G t y i (FocalChart.projL i (a • x + b • x')) q =
      a * G.d2G t y i (FocalChart.projL i x) q + b * G.d2G t y i (FocalChart.projL i x') q := by
  rw [projL_add, projL_smul, projL_smul, map_add, map_smul, map_smul]; rfl

theorem Theta_zero (ρ : ℂ) (i : Fin 3) (p : Idx m₁ m₂ m₃ → ℂ) : G.Theta t v ρ i 0 p = 0 := by
  have := Theta_smul (G := G) (t := t) (v := v) ρ i 0 0 p
  rw [zero_smul, zero_mul] at this; exact this

theorem Theta_finsum (ρ : ℂ) (i : Fin 3) (s : Finset (Fin 3)) (c : Fin 3 → ℂ) (x : Fin 3 → Idx m₁ m₂ m₃ → ℂ)
    (p : Idx m₁ m₂ m₃ → ℂ) :
    G.Theta t v ρ i (∑ a ∈ s, c a • x a) p = ∑ a ∈ s, c a * G.Theta t v ρ i (x a) p := by
  induction s using Finset.induction_on with
  | empty => simp [Theta_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Theta_add, Theta_smul, ih]

/-- the first identity at nearby points of `E`, in the form used for the second identity -/
def NBKill (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (i : Fin 3) : Prop :=
  ∀ᶠ v' in 𝓝 v, v' ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → ∀ g ∈ G.Kker T t v', G.nu t v' g i = 0 →
    ∀ p, G.d2G t v' i (FocalChart.projL i g) (FocalChart.projL i p) = 0

namespace GoodPt

variable (Q : GoodPt G T t v)

theorem omega_B (H2 : Hess2 G T t v Q.ρ₀) {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} (hvs : ∀ j, vs j ∈ G.Kker T t v)
    (hνvs : ∀ j, G.nu t v (vs j) = Pi.single j 1)
    (A : Fin 3 → (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) (hA : ∀ j, G.Represents T t v Q.ρ₀ (vs j) (A j))
    (i : Fin 3) {z : Idx m₁ m₂ m₃ → ℂ} (hz : G.nu t v z = 0) {p : Idx m₁ m₂ m₃ → ℂ} (hp : G.nu t v p = 0) :
    G.ωth T t v Q.ρ₀ (A (i + 1) (A (i + 2) z) - A (i + 2) (A (i + 1) z)) p = G.Theta t v Q.ρ₀ i z p := by
  have h := H2 _ (hvs (i + 1)) _ (hvs (i + 2)) (A _) (A _) (hA _) (hA _) z hz p hp
  rwa [hνvs, hνvs, det3_eq, det3_single_cyc] at h

theorem rep_unique {g : Idx m₁ m₂ m₃ → ℂ} {A A' : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)}
    (hA : G.Represents T t v Q.ρ₀ g A) (hA' : G.Represents T t v Q.ρ₀ g A') (z : Idx m₁ m₂ m₃ → ℂ) :
    A z - A' z ∈ G.Kker T t v :=
  (Q.rad _).1 fun q => by rw [Q.ωth_sub_left, hA, hA', sub_self]

theorem B_congr {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} (hvs : ∀ j, vs j ∈ G.Kker T t v)
    {A : Fin 3 → (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)} (hA : ∀ j, G.Represents T t v Q.ρ₀ (vs j) (A j))
    (j k : Fin 3) {x x' : Idx m₁ m₂ m₃ → ℂ} (hx : x - x' ∈ G.Kker T t v) :
    (A j (A k x) - A k (A j x)) - (A j (A k x') - A k (A j x')) ∈ G.Kker T t v := by
  have e : (A j (A k x) - A k (A j x)) - (A j (A k x') - A k (A j x')) =
      (A j (A k x) - A j (A k x')) - (A k (A j x) - A k (A j x')) := by abel
  rw [e]
  exact Kker_sub (Q.rep_congr (hvs j) (hA j) (Q.rep_congr (hvs k) (hA k) hx))
    (Q.rep_congr (hvs k) (hA k) (Q.rep_congr (hvs j) (hA j) hx))

set_option maxHeartbeats 1600000 in
/-- `ω(B_i A_m z, p) = −ρ₀ D³G_i(w, π_i v_m, π_i p)` -/
theorem omega_BA (hHol : HolFDeriv) (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) (hsep : Sep G)
    (hpt : G.Pt t v) (H2 : Hess2 G T t v Q.ρ₀) {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} (hvs : ∀ j, vs j ∈ G.Kker T t v)
    (hνvs : ∀ j, G.nu t v (vs j) = Pi.single j 1)
    (A : Fin 3 → (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) (hA : ∀ j, G.Represents T t v Q.ρ₀ (vs j) (A j))
    (i : Fin 3) {m : Fin 3} (hm : m ≠ i) (NB : NBKill G T t v i)
    {w : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    {p : Idx m₁ m₂ m₃ → ℂ} (hp : G.nu t v p = 0) :
    G.ωth T t v Q.ρ₀ (A (i + 1) (A (i + 2) (A m (tg G t v w))) - A (i + 2) (A (i + 1) (A m (tg G t v w)))) p =
      -Q.ρ₀ * D3 G t v i w (FocalChart.projL i (vs m)) (FocalChart.projL i p) := by
  have hvsl : v ∈ slice G t := pt_mem_box G hpt
  have hv := hpt.2.2.1
  have hz : G.nu t v (tg G t v w) = 0 := nu_tg hn hsep (differentiableAt_p hG hvsl) hv hw
  set z := tg G t v w
  have NB0 := NB.self_of_nhds hv
  have hνmi : G.nu t v (vs m) i = 0 := by rw [hνvs]; exact Pi.single_eq_of_ne' hm _
  obtain ⟨Jh, eh, h', hEh, hhd, hhK, hh'⟩ := Q.dsec hn hG hpt hw hz (hvs m)
  obtain ⟨Jk, ek, k', hEk, hkd, hkK, -⟩ := Q.dsec hn hG hpt hw hz (hvs i)
  set hs := fun s : ℂ => kv T hn Jh (t, v + s • w) (pu G (t, v + s • w)) eh
  set ks := fun s : ℂ => kv T hn Jk (t, v + s • w) (pu G (t, v + s • w)) ek
  have hs0 : hs 0 = vs m := by simp only [hs, zero_smul, add_zero]; exact hEh.symm
  have ks0 : ks 0 = vs i := by simp only [ks, zero_smul, add_zero]; exact hEk.symm
  have hNh := hasDerivAt_nu_moving hHol hG hvsl w hhd i
  have hNk := hasDerivAt_nu_moving hHol hG hvsl w hkd i
  have hDh := hasDerivAt_d2_moving hHol hG hvsl w hhd i p
  have hDk := hasDerivAt_d2_moving hHol hG hvsl w hkd i p
  have hline : Tendsto (fun s : ℂ => v + s • w) (𝓝 0) (𝓝 v) := by
    have := (hasDerivAt_line v w).continuousAt.tendsto
    simpa using this
  have hzero : (fun s => G.nu t (v + s • w) (ks s) i * G.d2G t (v + s • w) i (FocalChart.projL i (hs s))
      (FocalChart.projL i p) - G.nu t (v + s • w) (hs s) i * G.d2G t (v + s • w) i (FocalChart.projL i (ks s))
      (FocalChart.projL i p)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hline.eventually NB, hhK, hkK] with s hs1 hs2 hs3
    set a := G.nu t (v + s • w) (ks s) i
    set b := G.nu t (v + s • w) (hs s) i
    have hgK : a • hs s + (-b) • ks s ∈ G.Kker T t (v + s • w) := Kker_add (Kker_smul _ hs2) (Kker_smul _ hs3)
    have hgν : G.nu t (v + s • w) (a • hs s + (-b) • ks s) i = 0 := by
      rw [← nuL_apply_Q, map_add, map_smul, map_smul]
      simp only [Pi.add_apply, Pi.smul_apply, nuL_apply_Q, smul_eq_mul, a, b]; ring
    have := hs1 (Submodule.add_mem _ hv (Submodule.smul_mem _ s hw)) _ hgK hgν p
    rw [d2G_lin] at this
    show a * _ - b * _ = 0
    linear_combination this
  have hF := (hNk.mul hDh).sub (hNh.mul hDk)
  have hF0 := hF.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq hzero)
  simp only [zero_smul, add_zero, hs0, ks0, hνvs, Pi.single_eq_same] at hF0
  rw [show (Pi.single m (1 : ℂ) : Fin 3 → ℂ) i = 0 from Pi.single_eq_of_ne' hm _,
    NB0 (vs m) (hvs m) hνmi p] at hF0
  -- `d²G_i(w, π v_m) = 0`
  have hwm : G.d2G t v i w (FocalChart.projL i (vs m)) = 0 := by
    rw [d2G_sep hHol hG hsep hvsl hv i hw (projL_mem_E hn i _), d2G_symm hHol hG hvsl, ← projL_tg (G := G) (t := t) (v := v) hn hw i]
    exact NB0 (vs m) (hvs m) hνmi _
  simp only [hwm, mul_zero, add_zero, zero_add, zero_mul, one_mul] at hF0
  -- `hF0 : D3 + d²G(π h', π p) = ν_i(h') d²G(π v_i, π p)`
  set z' := h' - ∑ a, G.nu t v h' a • vs a
  have hz'T : G.nu t v z' = 0 := decompT hνvs h'
  have hΘz' : G.Theta t v Q.ρ₀ i z' p = -Q.ρ₀ * D3 G t v i w (FocalChart.projL i (vs m)) (FocalChart.projL i p) := by
    have e : z' = h' + ∑ a, (-G.nu t v h' a) • vs a := by
      simp only [z', neg_smul, Finset.sum_neg_distrib]; abel
    rw [e, Theta_add, Theta_finsum, Finset.sum_eq_single i]
    · simp only [FocalChart.Theta]
      linear_combination Q.ρ₀ * hF0
    · intro a _ ha
      rw [FocalChart.Theta, NB0 (vs a) (hvs a) (by rw [hνvs]; exact Pi.single_eq_of_ne' ha _) p]; ring
    · intro h; exact absurd (Finset.mem_univ i) h
  have hdiff : z' - A m z ∈ G.Kker T t v := by
    have e : z' - A m z = (z' - h') + (h' - Q.A (vs m) z) + (Q.A (vs m) z - A m z) := by abel
    rw [e]
    refine Kker_add (Kker_add ?_ hh') (Q.rep_unique (Q.hA _ (hvs m)) (hA m) z)
    have : z' - h' = -(∑ a, G.nu t v h' a • vs a) := by simp only [z']; abel
    rw [this, ← neg_one_smul ℂ]
    exact Kker_smul _ (sumK hvs _)
  have hk := Q.ωth_K_left (Q.B_congr hvs hA (i + 1) (i + 2) hdiff) p
  rw [Q.ωth_sub_left, Q.omega_B H2 hvs hνvs A hA i hz'T hp, hΘz'] at hk
  linear_combination -hk

/-- **B3.7 (3), second identity**: `[A_m, B_i] ≡ 0` modulo `K` for `m ≠ i` -/
theorem second_identity (hHol : HolFDeriv) (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) (hsep : Sep G)
    (hpt : G.Pt t v) (H2 : Hess2 G T t v Q.ρ₀) {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} (hvs : ∀ j, vs j ∈ G.Kker T t v)
    (hνvs : ∀ j, G.nu t v (vs j) = Pi.single j 1)
    (A : Fin 3 → (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) (hA : ∀ j, G.Represents T t v Q.ρ₀ (vs j) (A j))
    (i : Fin 3) {m : Fin 3} (hm : m ≠ i) (NB : NBKill G T t v i) :
    ∀ z p, G.ωth T t v Q.ρ₀ ((A m ∘ₗ (A (i + 1) ∘ₗ A (i + 2) - A (i + 2) ∘ₗ A (i + 1)) -
      (A (i + 1) ∘ₗ A (i + 2) - A (i + 2) ∘ₗ A (i + 1)) ∘ₗ A m) z) p = 0 := by
  have hvsl : v ∈ slice G t := pt_mem_box G hpt
  have hv := hpt.2.2.1
  have hp' := differentiableAt_p hG hvsl
  set B := A (i + 1) ∘ₗ A (i + 2) - A (i + 2) ∘ₗ A (i + 1)
  have hBx : ∀ x, B x = A (i + 1) (A (i + 2) x) - A (i + 2) (A (i + 1) x) := fun x => rfl
  have hqE : FocalChart.projL i (vs m) ∈ (zeroSum : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := projL_mem_E hn i _
  have sym : ∀ z p, G.nu t v z = 0 → G.nu t v p = 0 →
      G.ωth T t v Q.ρ₀ (B (A m z)) p = G.ωth T t v Q.ρ₀ (B (A m p)) z := by
    intro z p hz hp
    obtain ⟨w, hw, rfl⟩ := (mem_Ttan_iff hn hsep Q.ht hp' hv z).1 hz
    obtain ⟨wp, hwp, rfl⟩ := (mem_Ttan_iff hn hsep Q.ht hp' hv p).1 hp
    rw [hBx, hBx, Q.omega_BA hHol hn hG hsep hpt H2 hvs hνvs A hA i hm NB hw hp,
      Q.omega_BA hHol hn hG hsep hpt H2 hvs hνvs A hA i hm NB hwp hz, projL_tg hn hw, projL_tg hn hwp,
      D3_sep hHol hG hsep hvsl hv i hw hqE (restr_mem hwp i), D3_symm13 hHol hG hvsl,
      ← D3_sep hHol hG hsep hvsl hv i hwp hqE (restr_mem hw i)]
  have skew : ∀ x y, G.ωth T t v Q.ρ₀ (B x) y = -G.ωth T t v Q.ρ₀ x (B y) := by
    intro x y
    rw [hBx, hBx, Q.ωth_sub_left, Q.ωth_sub_right, Q.rep_sa (hA _), Q.rep_sa (hA _), Q.rep_sa (hA _),
      Q.rep_sa (hA _)]
    ring
  set X := A m ∘ₗ B - B ∘ₗ A m
  have hXx : ∀ x, X x = A m (B x) - B (A m x) := fun x => rfl
  have hXK : ∀ k ∈ G.Kker T t v, X k ∈ G.Kker T t v := by
    intro k hk
    have hBK : ∀ x ∈ G.Kker T t v, B x ∈ G.Kker T t v := fun x hx => by
      rw [hBx]
      exact Kker_sub (Q.rep_K (hvs _) (hA _) (Q.rep_K (hvs _) (hA _) hx))
        (Q.rep_K (hvs _) (hA _) (Q.rep_K (hvs _) (hA _) hx))
    rw [hXx]
    exact Kker_sub (Q.rep_K (hvs m) (hA m) (hBK k hk)) (hBK _ (Q.rep_K (hvs m) (hA m) hk))
  have onT : ∀ z, G.nu t v z = 0 → ∀ p, G.ωth T t v Q.ρ₀ (X z) p = 0 := by
    intro z hz
    refine Q.ωth_ext hvs hνvs fun p hp => ?_
    rw [hXx, Q.ωth_sub_left, Q.rep_sa (hA m), skew, ωth_skew Q.ρ₀ z, ← sym z p hz hp]
    ring
  intro z p
  have e : z = (z - ∑ a, G.nu t v z a • vs a) + ∑ a, G.nu t v z a • vs a := by abel
  rw [e, map_add, Q.ωth_add_left, onT _ (decompT hνvs z), Q.ωth_K_left (hXK _ (sumK hvs _)), add_zero]

end GoodPt

end S3Q
