import P.S45.BranchLibQBase
import P.S45.BranchLibQChartSecond

/-!
# B3.6 at a good point: line bound, isotropic radical, the identity (1)

Continuation of `ChartSecond.lean`.
-/

open Matrix Module Circle Fuchs Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ}

namespace GoodPt

variable (Q : GoodPt G T t v)

theorem rho_eq {ρ : ℂ} (hρ : DetRel G T t v ρ) : ρ = Q.ρ₀ := by
  choose hb hbK hbν using Q.hi
  have hb' : ∀ m, G.nu t v (hb (Pi.single m 1)) = Pi.single m 1 := fun m => hbν _
  rw [rho_unique (h := fun m => hb (Pi.single m 1)) (fun m => hbK _) hb' hρ,
    rho_unique (h := fun m => hb (Pi.single m 1)) (fun m => hbK _) hb' Q.rel]

/-- maximal rank and the second forms there are symmetric -/
theorem isMax (x : Idx m₁ m₂ m₃ → ℂ) (hx : (T.Lt t x).rank = twoR T) :
    Claim4.IsMaxPoint (tri (T.tauExp t)) x := by
  intro ξ
  rw [Trio.tri_eq_toLin, Trio.tri_eq_toLin, Claim4.finrank_range_toLinearMap₂',
    Claim4.finrank_range_toLinearMap₂']
  show (T.Lt t ξ).rank ≤ (T.Lt t x).rank
  rw [hx]; exact rank_Lt_le_twoR T t ξ

theorem second_symm (x : Idx m₁ m₂ m₃ → ℂ) (hx : (T.Lt t x).rank = twoR T) (p q h h' σ₁ σ₂ σ₃ σ₄ : Idx m₁ m₂ m₃ → ℂ)
    (hh : tri (T.tauExp t) x h = 0) (hh' : tri (T.tauExp t) x h' = 0)
    (h1 : tri (T.tauExp t) x σ₁ = tri (T.tauExp t) p h) (h2 : tri (T.tauExp t) x σ₂ = tri (T.tauExp t) q h')
    (h3 : tri (T.tauExp t) x σ₃ = tri (T.tauExp t) p h') (h4 : tri (T.tauExp t) x σ₄ = tri (T.tauExp t) q h) :
    tri (T.tauExp t) x σ₁ σ₂ = tri (T.tauExp t) x σ₃ σ₄ := by
  have hL : ∀ ξ u, tri (T.tauExp t) ξ u u = 0 := fun ξ u => (alt3_tauExp T t).self23 ξ u
  obtain ⟨β, hβ⟩ := Claim4.exists_isSecond hL (GoodPt.isMax x hx) p q
  have e1 := hβ ⟨h, hh⟩ ⟨h', hh'⟩ σ₁ σ₂ h1 h2
  have e2 := hβ ⟨h', hh'⟩ ⟨h, hh⟩ σ₃ σ₄ h3 h4
  rw [← e1, ← e2]
  exact hβ.symm hL (GoodPt.isMax x hx) _ _

/-- **the pencil at a good point** -/
theorem line_data (hbound : twoR T ≤ twoK T + 2) (hrk : (T.Lt t (G.y t v)).rank = twoK T)
    {w : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ G.Kker T t v) (hνw : G.nu t v w ≠ 0) :
    ∃ Pd : PencilData (tri (T.tauExp t)) (G.y t v) Q.u,
      (∀ k ∈ G.Kker T t v, ∀ c : ℂ, G.nu t v (k - c • w) = 0 → Pd.InPencil k) ∧
      (∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 ∧ (gramB (Pd.B s) Pd.b).det ≠ 0 ∧
        (T.Lt t (G.y t v + s • Pd.w)).rank = twoR T) ∧
      ∀ (i : Fin 3) (p q : Idx m₁ m₂ m₃ → ℂ), p ∈ (onList i : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) →
        q ∈ (onList i : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) → ∀ h ∈ G.Kker T t v, ∀ h' ∈ G.Kker T t v,
        Tendsto (fun s => tri (T.tauExp t) (G.y t v + s • Pd.w) (Pd.σ s p h) (Pd.σ s q h')) (𝓝[≠] 0)
          (𝓝 (t * Q.Bt p q h h')) := by
  set τ := tri (T.tauExp t)
  set η := τ (Q.u 0) (Q.u 1) (Q.u 2)
  have hη : η ≠ 0 := Q.D.vol
  have hNw : nrm τ Q.u w ≠ 0 := fun h => hνw ((Q.hD w).1 h)
  have ha : η⁻¹ • nrm τ Q.u w ≠ 0 := smul_ne_zero (inv_ne_zero hη) hNw
  obtain ⟨Pd, hPa⟩ := PencilData.exists_of Q.D ha
  have hPdD : Pd.D = Q.D := rfl
  have hnrmPw : nrm τ Q.u Pd.w = nrm τ Q.u w := by
    rw [Pd.nrm_w, hPa, smul_smul, show Pd.η = η from rfl, mul_inv_cancel₀ hη, one_smul]
  refine ⟨Pd, ?_, ?_, ?_⟩
  · intro k hk c hc
    have hNk : nrm τ Q.u (k - c • w) = 0 := (Q.hD _).2 hc
    rw [map_sub, map_smul, sub_eq_zero] at hNk
    have hκ : Pd.κ k = c := by
      rw [PencilData.κ, hNk, Pi.smul_apply, smul_eq_mul, ← hnrmPw, Pd.nrm_w, Pi.smul_apply, smul_eq_mul]
      field_simp [Pd.η_ne, Pd.ha]
    refine ⟨(mem_Kker_iff G T t v k).1 hk, ?_⟩
    rw [hκ, hNk, ← hnrmPw, Pd.nrm_w, smul_smul, mul_comm]
  · filter_upwards [Pd.eventually_good, self_mem_nhdsWithin] with s ⟨hs1, hs2⟩ hs0
    refine ⟨hs0, hs1, ?_⟩
    have h1 := finrank_ker_add_rank T t (G.y t v + s • Pd.w)
    have h2 := finrank_ker_add_rank T t (G.y t v)
    have h3 := rank_Lt_le_twoR T t (G.y t v + s • Pd.w)
    omega
  · intro i p q hp hq h hh h' hh'
    have hPwK : Pd.w ∈ G.Kker T t v := (mem_Kker_iff G T t v _).2 Pd.hw
    have hpole := Q.no_pole hPwK hp hq
    have hf : ∀ {p h : Idx m₁ m₂ m₃ → ℂ}, h ∈ G.Kker T t v → ∀ h₀, τ (G.y t v) h₀ = 0 → nrm τ Q.u h₀ = 0 →
        τ p h h₀ = 0 := fun hh h₀ h1 h2 => Q.tau_vanish_H hh h1 h2
    have hlim := Pd.tendsto_W (hf hh) (hf hh') (Q.tresp (p := p) hh) (Q.tresp (p := q) hh')
    rw [Q.pair_A] at hlim
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Pd.eventually_good, self_mem_nhdsWithin] with s hs hs0
    rw [Pd.gram_pencil s hs0 hs.1, show Pd.D = Q.D from rfl, hpole, mul_zero, add_zero]

/-- **symmetry on `H₀ ⊕ ℂ w`** -/
theorem Bt_symm (hbound : twoR T ≤ twoK T + 2) (hrk : (T.Lt t (G.y t v)).rank = twoK T)
    {w : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ G.Kker T t v) (hνw : G.nu t v w ≠ 0) {i : Fin 3}
    {p q : Idx m₁ m₂ m₃ → ℂ} (hp : p ∈ (onList i : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (hq : q ∈ (onList i : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) {h h' : Idx m₁ m₂ m₃ → ℂ} {c c' : ℂ}
    (hh : h ∈ G.Kker T t v) (hh' : h' ∈ G.Kker T t v) (hc : G.nu t v (h - c • w) = 0)
    (hc' : G.nu t v (h' - c' • w) = 0) : Q.Bt p q h h' = Q.Bt p q h' h := by
  obtain ⟨Pd, hIn, hev, hlim⟩ := Q.line_data hbound hrk hw hνw
  have hP := hIn h hh c hc
  have hP' := hIn h' hh' c' hc'
  have l1 := hlim i p q hp hq h hh h' hh'
  have l2 := hlim i p q hp hq h' hh' h hh
  have heq : ∀ᶠ s in 𝓝[≠] (0 : ℂ), tri (T.tauExp t) (G.y t v + s • Pd.w) (Pd.σ s p h) (Pd.σ s q h') =
      tri (T.tauExp t) (G.y t v + s • Pd.w) (Pd.σ s p h') (Pd.σ s q h) := by
    filter_upwards [hev] with s hs
    obtain ⟨hs0, hs1, hs2⟩ := hs
    exact GoodPt.second_symm _ hs2 p q h h' _ _ _ _ (Pd.ker_x s hP) (Pd.ker_x s hP')
      (Pd.resp_x s hs0 hs1 p hP) (Pd.resp_x s hs0 hs1 q hP') (Pd.resp_x s hs0 hs1 p hP') (Pd.resp_x s hs0 hs1 q hP)
  have := tendsto_nhds_unique (l1.congr' heq) l2
  exact mul_left_cancel₀ Q.ht this

/-- **the rank bound on `H₀ ⊕ ℂ w`** -/
theorem Bt_bound (hbound : twoR T ≤ twoK T + 2) (hrk : (T.Lt t (G.y t v)).rank = twoK T)
    {w : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ G.Kker T t v) (hνw : G.nu t v w ≠ 0) {m ι : Type*} [Fintype m]
    [Fintype ι] [DecidableEq ι] (l : m → Fin 3) (ps qs : m → Idx m₁ m₂ m₃ → ℂ)
    (hps : ∀ a, ps a ∈ (onList (l a) : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)))
    (hqs : ∀ a, qs a ∈ (onList (l a) : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (coef : m → ℂ)
    (h h' : ι → Idx m₁ m₂ m₃ → ℂ) (c c' : ι → ℂ) (hh : ∀ i, h i ∈ G.Kker T t v)
    (hh' : ∀ i, h' i ∈ G.Kker T t v) (hc : ∀ i, G.nu t v (h i - c i • w) = 0)
    (hc' : ∀ i, G.nu t v (h' i - c' i • w) = 0)
    (hdet : (Matrix.of fun i j => ∑ a, coef a * Q.Bt (ps a) (qs a) (h i) (h' j)).det ≠ 0) :
    Fintype.card ι ≤ bDs T := by
  obtain ⟨Pd, hIn, hev, hlim⟩ := Q.line_data hbound hrk hw hνw
  set Gr : ℂ → Matrix ι ι ℂ := fun s => Matrix.of fun i j => ∑ a, coef a *
    tri (T.tauExp t) (G.y t v + s • Pd.w) (Pd.σ s (ps a) (h i)) (Pd.σ s (qs a) (h' j))
  have hGr : Tendsto Gr (𝓝[≠] 0) (𝓝 (t • Matrix.of fun i j => ∑ a, coef a * Q.Bt (ps a) (qs a) (h i) (h' j))) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    simp only [Gr, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine tendsto_finsetSum _ fun a _ => ?_
    have := (hlim (l a) _ _ (hps a) (hqs a) _ (hh i) _ (hh' j)).const_mul (coef a)
    convert this using 2; ring
  have hdet' : Tendsto (fun s => (Gr s).det) (𝓝[≠] 0)
      (𝓝 ((t • Matrix.of fun i j => ∑ a, coef a * Q.Bt (ps a) (qs a) (h i) (h' j)).det)) :=
    ((Continuous.matrix_det continuous_id).tendsto _).comp hGr
  have hne : (t • Matrix.of fun i j => ∑ a, coef a * Q.Bt (ps a) (qs a) (h i) (h' j)).det ≠ 0 := by
    rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ Q.ht) hdet
  obtain ⟨s, ⟨hs0, hs1, hs2⟩, hs3⟩ := (hev.and (hdet'.eventually_ne hne)).exists
  have hP := fun i => hIn (h i) (hh i) (c i) (hc i)
  have hP' := fun i => hIn (h' i) (hh' i) (c' i) (hc' i)
  exact gram_le_bDs_exp' T t hs2 l ps qs hps hqs coef h h' (fun i => Pd.ker_x s (hP i))
    (fun i => Pd.ker_x s (hP' i)) (fun a i => Pd.σ s (ps a) (h i)) (fun a i => Pd.σ s (qs a) (h' i))
    (fun a i => Pd.resp_x s hs0 hs1 _ (hP i)) (fun a i => Pd.resp_x s hs0 hs1 _ (hP' i)) hs3

end GoodPt

end S3Q
