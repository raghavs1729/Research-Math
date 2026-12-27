import P.S3.GraphPtPolarIdC
import P.S3.GraphPtPolarBr
import P.S3.GraphPtPolarBr2

/-!
# S3/GraphPtPolarId — `S3.GPt.PolarIdent` (piece (ii) of the seed), from named inputs

`polarIdent_proof`: `PolarIdent MM S3 ED sℓ` from `UnitaryRankBound`, `GraphPolar … sℓ` and `d ≥ 1`.

The field: `Y* = d · Y^K` (`polar_field`, GraphPtPolarIdB.lean), `Y^K` a section over `ℂ(z,x)` whose substitution
`Y'' = N/D` (`N`, `D ∈ ℂ[s,v,t]`, `D(0,v,t) ≢ 0`) is regular at `s = 0` with list sums `≡ r`.

The analytic argument (`analytic_core`): at `q = (s, v, t)` near a generic base point, with `p = polarPt q`,
`s β_0(q) / d(p) = ν_0(Z_{−τ} N(q)) / (βc_0(q) D(q)) =: ξ(q)`, continuous at the base point with value `1`
(`ν` at `τ = 0` is the list sum, `S3.GPt.nu_tendsto`; `βc_0 = r_0` there). If `u ∉ orbit(sℓ)`, the orbit
polynomial of `orbit(u)` gives `ξ^n + Σ_{k<n} a_k(q) ξ^k = 0` with `a_k = N_k/D_k → 0` (`coeff_data`), so
`|ξ(q)| ≤ 1/2` near the base point off a proper algebraic set (`root_small`): contradiction.
-/

open MvPolynomial Circle Filter Topology

noncomputable section

namespace S3.GPt.PolarId

open S3.PV S3.PI S3.G16 S3.O15

variable {m₁ m₂ m₃ : ℕ}

local notation "K" => Kzx m₁ m₂ m₃
local notation "Kb" => Kbar m₁ m₂ m₃
local notation "R" => MvPolynomial (ZX m₁ m₂ m₃) ℂ

/-- `τ = log(1 + s)` -/
def tauQ (q : SV m₁ m₂ m₃ → ℂ) : ℂ := Complex.log (1 + q none)

/-- `Z_{−τ} N(q)` -/
def wfQ (T : Trio m₁ m₂ m₃) (Nv : Idx m₁ m₂ m₃ → Rst m₁ m₂ m₃) (q : SV m₁ m₂ m₃ → ℂ) : Idx m₁ m₂ m₃ → ℂ :=
  Zt T (-tauQ q) fun a => eval q (Nv a)

/-- `ξ(q) = ν_0(Z_{−τ} N(q)) / (βc_0(q) D(q))` -/
def xiQ (T : Trio m₁ m₂ m₃) (G : FocalChart m₁ m₂ m₃) (vc : (SV m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ)
    (βc : (SV m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ) (Nv : Idx m₁ m₂ m₃ → Rst m₁ m₂ m₃) (Dv : Rst m₁ m₂ m₃)
    (q : SV m₁ m₂ m₃ → ℂ) : ℂ :=
  G.nu (tauQ q) (vc q) (wfQ T Nv q) 0 / (βc q 0 * eval q Dv)

set_option maxHeartbeats 1000000 in
/-- **the analytic argument** -/
theorem analytic_core {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃}
    {G : FocalChart m₁ m₂ m₃} (hG : IsFocalChart T Rsp G)
    (Ys : Idx m₁ m₂ m₃ → R) (d : R) (Nv : Idx m₁ m₂ m₃ → Rst m₁ m₂ m₃) (Dv : Rst m₁ m₂ m₃)
    (hYs : ∀ a, polarSubE (Ys a) * Dv = polarSubE d * Nv a)
    (hsum0 : rnumP T Rsp 0 * red0 Dv =
      D0 Rsp * red0 (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = 0), Nv a))
    (vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ) (hv1 : eval vt (D0 Rsp) ≠ 0) (hv2 : eval vt (rnumP T Rsp 0) ≠ 0)
    (hv3 : eval vt (red0 Dv) ≠ 0) (hρ : ‖wOf vt - G.v₀‖ < G.ρ)
    {N : Set (SV m₁ m₂ m₃ → ℂ)} {vc wc : (SV m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ}
    {βc : (SV m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ} (hC : ChartData T Rsp G vt N vc wc βc)
    {n : ℕ} (hn : 0 < n) (N₁ : Polynomial R) (D : R) (hD : D ≠ 0) (hd0 : d ≠ 0)
    (hdeg : N₁.natDegree ≤ n) (hlead : N₁.coeff n = D)
    (Nk Dk : ℕ → Rst m₁ m₂ m₃) (hDk : ∀ k < n, eval vt (red0 (Dk k)) ≠ 0) (hNk : ∀ k < n, red0 (Nk k) = 0)
    (hid : ∀ k < n, X none ^ (n - k) * polarSubE (N₁.coeff k) * Dk k =
      Nk k * polarSubE D * polarSubE d ^ (n - k))
    (hroot : ∀ q ∈ N, q none ≠ 0 →
      (N₁.map (eval (polarPt q))).eval
        (betaF T G (Complex.log (1 + q none)) (vc q) (wc q) 0 fun a => eval (polarPt q) (Ys a)) = 0) :
    False := by
  classical
  obtain ⟨hN, hvc, hwc, hβc, hvc0, hwc0, hβ0, hch⟩ := hC
  set b := baseQ vt with hb
  have hbn : b none = 0 := rfl
  -- the response at the base point
  have hden : ∀ l, eval (wOf vt) (Rsp.den l) ≠ 0 := by
    intro l h
    apply hv1
    rw [D0, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by rw [eval_denP, h])
  set r := pOf T vt 0 + Rsp.F 0 (wOf vt) with hr
  have hrn : eval vt (rnumP T Rsp 0) = eval vt (D0 Rsp) * r := eval_rnum T Rsp vt hden 0
  have hr0 : r ≠ 0 := fun h => hv2 (by rw [hrn, h, mul_zero])
  have hls : ∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = 0), eval vt (red0 (Nv a)) =
      r * eval vt (red0 Dv) := by
    have h1 := congrArg (eval vt) hsum0
    simp only [map_mul, map_sum] at h1
    rw [hrn] at h1
    exact mul_left_cancel₀ hv1 (by rw [← h1]; ring)
  -- continuity at the base point
  have hτb : tauQ b = 0 := by simp [tauQ, hbn]
  have hτd : DifferentiableAt ℂ (tauQ (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)) b := by
    have h1 : DifferentiableAt ℂ (fun q : SV m₁ m₂ m₃ → ℂ => 1 + q none) b :=
      (differentiableAt_const _).add (differentiableAt_pi.1 differentiableAt_id none)
    exact h1.clog (by simp [hbn])
  have hvcd : DifferentiableAt ℂ vc b := hvc.differentiableAt hN
  have hwfd : DifferentiableAt ℂ (wfQ T Nv) b := by
    refine differentiableAt_pi.2 fun a => ?_
    show DifferentiableAt ℂ (fun q => Complex.exp (-tauQ q * (T.startOf a : ℂ)) * eval q (Nv a)) b
    exact (hτd.neg.mul_const _).cexp.mul
      (differentiableAt_mvEval _ fun o => differentiableAt_pi.1 differentiableAt_id o)
  have htr : Tendsto (fun q => (tauQ q, vc q, wfQ T Nv q)) (𝓝 b) (𝓝 (0, vc b, wfQ T Nv b)) := by
    have h := (hτd.continuousAt.prodMk (hvcd.continuousAt.prodMk hwfd.continuousAt)).tendsto
    simp only [hτb] at h
    exact h
  have hnum : ContinuousAt (fun q => G.nu (tauQ q) (vc q) (wfQ T Nv q) 0) b := by
    have h := (nu_tendsto hG (vc b) (wfQ T Nv b) (by rw [hvc0]; exact hρ) 0).comp htr
    have e : G.nu (tauQ b) (vc b) (wfQ T Nv b) 0 = listSum 0 (wfQ T Nv b) := by
      rw [hτb]; simp [FocalChart.nu]
    show Tendsto _ _ (𝓝 (G.nu (tauQ b) (vc b) (wfQ T Nv b) 0))
    rw [e]; exact h
  have hβcont : ContinuousAt (fun q => βc q 0) b :=
    (continuous_apply 0).continuousAt.comp (hβc.continuousAt hN)
  have hDvcont : ContinuousAt (fun q => eval q Dv) b := (MvPolynomial.continuous_eval Dv).continuousAt
  have hβb : βc b 0 = r := by rw [hβ0]; rfl
  have hDvb : eval b Dv = eval vt (red0 Dv) := eval_baseQ vt Dv
  have hξc : ContinuousAt (xiQ T G vc βc Nv Dv) b :=
    hnum.div (hβcont.mul hDvcont) (by rw [hβb, hDvb]; exact mul_ne_zero hr0 hv3)
  have hξb : xiQ T G vc βc Nv Dv b = 1 := by
    have h1 : G.nu (tauQ b) (vc b) (wfQ T Nv b) 0 = r * eval vt (red0 Dv) := by
      rw [← hls, hτb]
      simp only [FocalChart.nu, zero_mul, add_zero]
      rw [Circle.listSum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [wfQ, hτb, Zt, neg_zero, zero_mul, Complex.exp_zero, one_mul]
      exact eval_baseQ vt _
    rw [xiQ, h1, hβb, hDvb]; exact div_self (mul_ne_zero hr0 hv3)
  -- neighbourhoods
  have hE1 : {q | 1 / 2 < ‖xiQ T G vc βc Nv Dv q‖} ∈ 𝓝 b :=
    Filter.mem_of_superset (hξc.norm.preimage_mem_nhds (Ioi_mem_nhds (a := (1 / 2 : ℝ))
      (by show (1 / 2 : ℝ) < ‖xiQ T G vc βc Nv Dv b‖; rw [hξb]; norm_num))) (fun q hq => hq)
  have hSc : ContinuousAt (fun q : SV m₁ m₂ m₃ → ℂ =>
      ∑ k ∈ Finset.range n, ‖eval q (Nk k) / eval q (Dk k)‖) b := by
    refine tendsto_finsetSum _ fun k hk => ?_
    exact ((MvPolynomial.continuous_eval (Nk k)).continuousAt.div
      (MvPolynomial.continuous_eval (Dk k)).continuousAt
      (by rw [eval_baseQ]; exact hDk k (Finset.mem_range.1 hk))).norm
  have hSb : ∑ k ∈ Finset.range n, ‖eval b (Nk k) / eval b (Dk k)‖ = 0 :=
    Finset.sum_eq_zero fun k hk => by
      rw [eval_baseQ, hNk k (Finset.mem_range.1 hk), map_zero, zero_div, norm_zero]
  have hE2 : {q : SV m₁ m₂ m₃ → ℂ |
      ∑ k ∈ Finset.range n, ‖eval q (Nk k) / eval q (Dk k)‖ < (1 / 2 : ℝ) ^ n} ∈ 𝓝 b :=
    hSc.preimage_mem_nhds (Iio_mem_nhds (by rw [hSb]; exact pow_pos (by norm_num) n))
  -- the polynomial
  set P : Rst m₁ m₂ m₃ := X none * polarSubE D * polarSubE d * Dv * ∏ k ∈ Finset.range n, Dk k with hP
  have hP0 : P ≠ 0 := by
    have hDv0 : Dv ≠ 0 := fun h => hv3 (by rw [h, map_zero, map_zero])
    have hpD : polarSubE D ≠ 0 := fun h => hD (polarSubE_injective (by rw [h, map_zero]))
    have hpd : polarSubE d ≠ 0 := fun h => hd0 (polarSubE_injective (by rw [h, map_zero]))
    have hDk0 : ∀ k ∈ Finset.range n, Dk k ≠ 0 := fun k hk h =>
      hDk k (Finset.mem_range.1 hk) (by rw [h, map_zero, map_zero])
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero _) hpD) hpd) hDv0)
      (Finset.prod_ne_zero_iff.2 hDk0)
  obtain ⟨q, hqU, hqP⟩ := exists_near_ne hP0 b (Filter.inter_mem (Filter.inter_mem hN hE1) hE2)
  obtain ⟨⟨hqN, hq1⟩, hq2⟩ := hqU
  have hqP' : eval q (X none) * eval q (polarSubE D) * eval q (polarSubE d) * eval q Dv *
      ∏ k ∈ Finset.range n, eval q (Dk k) ≠ 0 := by
    rw [hP] at hqP; simpa only [map_mul, map_prod] using hqP
  rw [eval_X, eval_polarSubE, eval_polarSubE] at hqP'
  set p := polarPt q with hp
  set s := q none with hs'
  have hs : s ≠ 0 := fun h0 => hqP' (by rw [h0]; ring)
  have hDp : eval p D ≠ 0 := fun h0 => hqP' (by rw [h0]; ring)
  have hdp : eval p d ≠ 0 := fun h0 => hqP' (by rw [h0]; ring)
  have hDvq : eval q Dv ≠ 0 := fun h0 => hqP' (by rw [h0]; ring)
  have hDkq : ∀ k ∈ Finset.range n, eval q (Dk k) ≠ 0 := fun k hk h0 =>
    hqP' (by rw [Finset.prod_eq_zero hk h0, mul_zero])
  obtain ⟨-, -, -, hνq⟩ := hch q hqN hs
  have hν0 : G.nu (tauQ q) (vc q) (wc q) 0 = s * βc q 0 := hνq 0
  set x := xiQ T G vc βc Nv Dv q with hx
  -- the value of `Y*` at the point
  have hYp : (fun a => eval p (Ys a)) = (eval p d / eval q Dv) • fun a => eval q (Nv a) := by
    funext a
    have h1 := congrArg (eval q) (hYs a)
    rw [map_mul, map_mul, eval_polarSubE, eval_polarSubE] at h1
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hDvq]
    exact h1
  have hβ : betaF T G (tauQ q) (vc q) (wc q) 0 (fun a => eval p (Ys a)) = eval p d * x / s := by
    rw [betaF, hYp, hν0]
    have h1 : Zt T (-tauQ q) ((eval p d / eval q Dv) • fun a => eval q (Nv a)) =
        (eval p d / eval q Dv) • wfQ T Nv q := by
      funext a; simp only [wfQ, Zt, Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, ← nuL_apply, (nuL G (tauQ q) (vc q)).map_smul, nuL_apply, Pi.smul_apply, smul_eq_mul, hx, xiQ]
    by_cases hβq : βc q 0 = 0
    · rw [hβq]; simp
    · field_simp
  have hroot' : (N₁.map (eval p)).eval (eval p d * x / s) = 0 := by
    rw [← hβ]; exact hroot q hqN hs
  rw [Polynomial.eval_eq_sum_range' (n := n + 1)
    (lt_of_le_of_lt (le_trans (Polynomial.natDegree_map_le) hdeg) (Nat.lt_succ_self n)),
    Finset.sum_range_succ] at hroot'
  simp only [Polynomial.coeff_map] at hroot'
  rw [hlead] at hroot'
  have hterm : ∀ k ∈ Finset.range n, eval p (N₁.coeff k) * (eval p d * x / s) ^ k =
      (eval p D * eval p d ^ n / s ^ n) * (eval q (Nk k) / eval q (Dk k) * x ^ k) := by
    intro k hk
    have hkn := Finset.mem_range.1 hk
    have h := congrArg (eval q) (hid k hkn)
    simp only [map_mul, map_pow, eval_X, eval_polarSubE] at h
    have hDk' := hDkq k hk
    have e1 : eval p d ^ n = eval p d ^ (n - k) * eval p d ^ k := by rw [← pow_add]; congr 1; omega
    have e2 : s ^ n = s ^ (n - k) * s ^ k := by rw [← pow_add]; congr 1; omega
    have hc : eval p (N₁.coeff k) =
        eval q (Nk k) * eval p D * eval p d ^ (n - k) / (s ^ (n - k) * eval q (Dk k)) := by
      rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ hs) hDk')]
      rw [← h]; ring
    rw [hc, e1, e2, div_pow, mul_pow]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hroot'
  have hfin : x ^ n + ∑ k ∈ Finset.range n, eval q (Nk k) / eval q (Dk k) * x ^ k = 0 := by
    have hc : eval p D * eval p d ^ n / s ^ n ≠ 0 :=
      div_ne_zero (mul_ne_zero hDp (pow_ne_zero _ hdp)) (pow_ne_zero _ hs)
    have h1 : (eval p D * eval p d ^ n / s ^ n) *
        (x ^ n + ∑ k ∈ Finset.range n, eval q (Nk k) / eval q (Dk k) * x ^ k) = 0 := by
      rw [← hroot', div_pow, mul_pow]
      field_simp
      ring
    exact (mul_eq_zero.1 h1).resolve_left hc
  have hfinal := root_small hn (fun k => eval q (Nk k) / eval q (Dk k)) x hfin hq2.le
  exact absurd hfinal (not_le.2 hq1)

/-- for one index `u`: a generic condition on the base point under which the root property forces
`u ∈ orbit(sℓ)` -/
theorem per_u {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃}
    {G : FocalChart m₁ m₂ m₃} (hG : IsFocalChart T Rsp G) (ED : EigenData T) (sℓ : Fin ED.n)
    (Ys : Idx m₁ m₂ m₃ → R) (d : R) (Nv : Idx m₁ m₂ m₃ → Rst m₁ m₂ m₃) (Dv : Rst m₁ m₂ m₃) (hd0 : d ≠ 0)
    (hYs : ∀ a, polarSubE (Ys a) * Dv = polarSubE d * Nv a)
    (hsum0 : rnumP T Rsp 0 * red0 Dv =
      D0 Rsp * red0 (∑ a ∈ Finset.univ.filter (fun a : Idx m₁ m₂ m₃ => listOf a = 0), Nv a))
    (hval : ∀ u', u' ≠ sℓ → ∃ μ : Kb,
      ED.lam u' (toBar fun a => algebraMap _ K (Ys a)) = algebraMap K Kb (algebraMap _ _ d) * μ ∧
        val (sΩ * κ μ) < 1)
    (u : Fin ED.n) :
    ∃ cu : Rvt m₁ m₂ m₃, cu ≠ 0 ∧ ∀ vt : Idx m₁ m₂ m₃ ⊕ Fin 3 → ℂ, eval vt cu ≠ 0 →
      eval vt (D0 Rsp) ≠ 0 → eval vt (rnumP T Rsp 0) ≠ 0 → eval vt (red0 Dv) ≠ 0 → ‖wOf vt - G.v₀‖ < G.ρ →
      ∀ (N : Set (SV m₁ m₂ m₃ → ℂ)) (vc wc : (SV m₁ m₂ m₃ → ℂ) → Idx m₁ m₂ m₃ → ℂ)
        (βc : (SV m₁ m₂ m₃ → ℂ) → Fin 3 → ℂ), ChartData T Rsp G vt N vc wc βc →
        ∀ (Q : Polynomial K) (D : R) (N₁ : Polynomial R), D ≠ 0 →
          Q.map (algebraMap K Kb) = ∏ u' ∈ orbitFinset ED u,
            (Polynomial.X - Polynomial.C (ED.lam u' (toBar fun a => algebraMap _ K (Ys a)))) →
          N₁.map (algebraMap _ K) = Polynomial.C (algebraMap _ K D) * Q →
          (∀ q ∈ N, q none ≠ 0 → ∀ i,
            (N₁.map (eval (polarPt q))).eval
              (betaF T G (Complex.log (1 + q none)) (vc q) (wc q) i
                fun a => eval (polarPt q) (Ys a)) = 0) →
          u ∈ orbitFinset ED sℓ := by
  classical
  by_cases hu : u ∈ orbitFinset ED sℓ
  · exact ⟨1, one_ne_zero, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => hu⟩
  by_cases hex : ∃ Q₀ : Polynomial K, Q₀.map (algebraMap K Kb) = ∏ u' ∈ orbitFinset ED u,
      (Polynomial.X - Polynomial.C (ED.lam u' (toBar fun a => algebraMap _ K (Ys a))))
  swap
  · exact ⟨1, one_ne_zero, fun _ _ _ _ _ _ _ _ _ _ _ Q _ _ _ hQ _ _ => absurd ⟨Q, hQ⟩ hex⟩
  obtain ⟨Q₀, hQ₀⟩ := hex
  obtain ⟨hn, hdeg, hco⟩ := coeff_data ED sℓ u hu Ys d hd0 hval Q₀ hQ₀
  have hco' : ∀ k, ∃ Nk Dk : Rst m₁ m₂ m₃, k < (orbitFinset ED u).card → (red0 Dk ≠ 0 ∧ red0 Nk = 0 ∧
      ∀ (D : R) (N₁ : Polynomial R), D ≠ 0 →
        N₁.map (algebraMap _ K) = Polynomial.C (algebraMap _ K D) * Q₀ →
        X none ^ ((orbitFinset ED u).card - k) * polarSubE (N₁.coeff k) * Dk =
          Nk * polarSubE D * polarSubE d ^ ((orbitFinset ED u).card - k)) := by
    intro k
    by_cases hk : k < (orbitFinset ED u).card
    · obtain ⟨Nk, Dk, h⟩ := hco k hk
      exact ⟨Nk, Dk, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hk⟩
  choose Nk Dk hND using hco'
  refine ⟨∏ k ∈ Finset.range (orbitFinset ED u).card, red0 (Dk k),
    Finset.prod_ne_zero_iff.2 fun k hk => (hND k (Finset.mem_range.1 hk)).1, ?_⟩
  intro vt hcu hv1 hv2 hv3 hρ N vc wc βc hC Q D N₁ hD hQ hN hroot
  exfalso
  have hQQ : Q = Q₀ := Polynomial.map_injective _ (algebraMap K Kb).injective (by rw [hQ, hQ₀])
  subst hQQ
  rw [map_prod] at hcu
  have hDk : ∀ k < (orbitFinset ED u).card, eval vt (red0 (Dk k)) ≠ 0 := fun k hk =>
    Finset.prod_ne_zero_iff.1 hcu k (Finset.mem_range.2 hk)
  exact analytic_core hG Ys d Nv Dv hYs hsum0 vt hv1 hv2 hv3 hρ hC hn N₁ D hD hd0
    (hdeg D N₁ hD hN).1 (hdeg D N₁ hD hN).2 Nk Dk hDk (fun k hk => (hND k hk).2.1)
    (fun k hk => (hND k hk).2.2 D N₁ hD hN) (fun q hq hs => hroot q hq hs 0)

/-- **`PolarIdent` from `UnitaryRankBound` and `GraphPolar`** -/
theorem polarIdent_of (hU : UnitaryRankBound) (MM : MatchedMinimum m₁ m₂ m₃)
    (S3 : S3Data MM.T) (ED : EigenData MM.T) (hd : ∀ s, 1 ≤ ED.d s) (sℓ : Fin ED.n)
    (hGP : O15.GraphPolar MM.T S3.Rsp ED sℓ) : PolarIdent MM S3 ED sℓ := by
  classical
  intro G hG _
  have hn3 := nonempty3_of_MM MM
  obtain ⟨Ys, d, Nv, Dv, hPK, hd0, hrD, hYs, hsum, hval⟩ :=
    polar_field MM.T hn3 (hU MM) S3.Rsp S3.hR ED hd sℓ hGP
  have hDn : ∀ l, denP S3.Rsp l ≠ 0 := denP_ne MM.T hn3 S3.Rsp S3.hR
  have hD0 : D0 S3.Rsp ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hDn l
  have hrn0 : rnumP MM.T S3.Rsp 0 ≠ 0 := by
    intro h
    have h1 := algK_rnumP MM.T S3.Rsp hDn 0
    rw [h, map_zero] at h1
    rcases mul_eq_zero.1 h1.symm with h2 | h2
    · exact hD0 (IsFractionRing.to_map_eq_zero_iff.1 h2)
    · exact rRespE_ne_zero MM.T S3.Rsp 0 h2
  choose cu hcu0 hcu using per_u hG ED sℓ Ys d Nv Dv hd0 hYs (hsum 0) hval
  refine ⟨Ys, hPK, D0 S3.Rsp * rnumP MM.T S3.Rsp 0 * red0 Dv * ∏ u, cu u,
    mul_ne_zero (mul_ne_zero (mul_ne_zero hD0 hrn0) hrD) (Finset.prod_ne_zero_iff.2 fun u _ => hcu0 u), ?_⟩
  intro vt hvt hρ N vc wc βc hC u Q D N₁ hD hQ hN hroot
  simp only [map_mul, map_prod] at hvt
  have h1 : eval vt (D0 S3.Rsp) ≠ 0 := fun h0 => hvt (by rw [h0]; ring)
  have h2 : eval vt (rnumP MM.T S3.Rsp 0) ≠ 0 := fun h0 => hvt (by rw [h0]; ring)
  have h3 : eval vt (red0 Dv) ≠ 0 := fun h0 => hvt (by rw [h0]; ring)
  have h4 : eval vt (cu u) ≠ 0 := fun h0 =>
    hvt (by rw [Finset.prod_eq_zero (Finset.mem_univ u) h0, mul_zero])
  exact hcu u vt h4 h1 h2 h3 hρ N vc wc βc hC Q D N₁ hD hQ hN hroot

/-- **`S3.GPt.PolarIdent`** (frozen statement of GraphPtSeedSel.lean), in the requested frame. The hypothesis
`PolarInput` is not used: the polar section is `S3.G16.polar_section` (from `UnitaryRankBound`). -/
theorem _root_.S3.GPt.polarIdent_proof (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T)
    (hd : ∀ s, 1 ≤ ED.d s) (sℓ : Fin ED.n) (hGP : O15.GraphPolar MM.T S3.Rsp ED sℓ) (_hP : O15.PolarInput)
    (hU : UnitaryRankBound) : PolarIdent MM S3 ED sℓ :=
  polarIdent_of hU MM S3 ED hd sℓ hGP

end S3.GPt.PolarId

#print axioms S3.GPt.polarIdent_proof
