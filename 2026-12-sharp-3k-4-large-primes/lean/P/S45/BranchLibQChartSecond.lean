import P.S45.BranchLibQBase
import P.S45.BranchLibQChartSchur

/-!
# B3.6 `secondForms_identity` at a good chart point (w2-a6.tex Lemma `w2-central`(a),(b))

At a chart point with the product structure and `NondegPt`, with `GoodPt` bundling the normal maps (B3.5):

* `Bt p q h h' = ω(A_h p, A_{h'} q)` for `h, h' ∈ K` (independent of the representing operators);
* `lineBound`: every combination of the symmetrized forms `B_{p,q} = Bt + Btᵀ` (`p, q` in one list) has rank at most
  `b_D` on every `H₀ ⊕ ℂ w` — the second forms at the maximal-rank points `y + s w` converge to `t · Bt` (no pole:
  `τ(w, νp, νq) = 0` because `ν(D_i)` is a line), and they are symmetric there;
* `secondForms_pt`: with `b_D = b_E` and a combination of rank `b_E` on `H₀` (`BEGood`), there are lifts `v_j ∈ K` of
  the unit vectors with `ω(A_j p, A_k q) = −ω(A_k p, A_j q)` for `p, q` in one list (conclusion).
-/

open Matrix Module Circle Fuchs Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
  {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ}

theorem nu_onList_ne {i j : Fin 3} (hij : i ≠ j) {z : Idx m₁ m₂ m₃ → ℂ}
    (hz : z ∈ (onList i : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) : G.nu t v z j = 0 := by
  have hl : listSum j z = 0 := by
    show ∑ a ∈ Finset.univ.filter (fun a => listOf a = j), z a = 0
    refine Finset.sum_eq_zero fun a ha => hz a ?_
    rw [(Finset.mem_filter.1 ha).2]; exact hij.symm
  have hp : FocalChart.projL j z = 0 := by
    funext a
    rw [FocalChart.projL, hl]
    split_ifs with h
    · rw [hz a (by rw [h]; exact hij.symm)]; simp
    · rfl
  simp only [FocalChart.nu, hl, hp, map_zero, mul_zero, add_zero]

theorem det3_onList {i : Fin 3} (a : Fin 3 → ℂ) {b c : Fin 3 → ℂ} (hb : ∀ j, j ≠ i → b j = 0)
    (hc : ∀ j, j ≠ i → c j = 0) : det3 a b c = 0 := by
  fin_cases i
  · rw [det3, hb 1 (by decide), hb 2 (by decide), hc 1 (by decide), hc 2 (by decide)]; ring
  · rw [det3, hb 0 (by decide), hb 2 (by decide), hc 0 (by decide), hc 2 (by decide)]; ring
  · rw [det3, hb 0 (by decide), hb 1 (by decide), hc 0 (by decide), hc 1 (by decide)]; ring

/-- the facts at a good point, bundled -/
structure GoodPt (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) where
  ρ₀ : ℂ
  hρ0 : ρ₀ ≠ 0
  ht : t ≠ 0
  hi : ∀ c : Fin 3 → ℂ, ∃ h ∈ G.Kker T t v, G.nu t v h = c
  rel : DetRel G T t v ρ₀
  iii : ∀ h ∈ G.Kker T t v, ∀ l ∈ G.Kker T t v, ∀ p, G.theta T t v ρ₀ h l p = 0
  νy : G.nu t v (G.y t v) = 0
  rad : ∀ z, (∀ p, G.ωth T t v ρ₀ z p = 0) ↔ z ∈ G.Kker T t v
  A : (Idx m₁ m₂ m₃ → ℂ) → (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)
  hA : ∀ h ∈ G.Kker T t v, G.Represents T t v ρ₀ h (A h)
  u : Fin 3 → Idx m₁ m₂ m₃ → ℂ
  D : NormalData (tri (T.tauExp t)) (G.y t v) u
  hD : ∀ d, nrm (tri (T.tauExp t)) u d = 0 ↔ G.nu t v d = 0

theorem exists_goodPt (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) (hsep : Sep G) (hpt : G.Pt t v)
    (hnd : NondegPt T G t v) : Nonempty (GoodPt G T t v) := by
  have ht : t ≠ 0 := norm_pos_iff.1 hpt.1
  obtain ⟨ρ₀, hρ0, hi, hrel, hiii, hiv, hv', hvi, -⟩ := normalMaps_pt hn hG hsep hpt hnd
  choose! A hA using hvi
  obtain ⟨u, -, D, hD⟩ := normalData_of_nondegPt hn hG hpt hnd
  have hp := differentiableAt_p hG (pt_mem_box G hpt)
  have hD' : ∀ d, nrm (tri (T.tauExp t)) u d = 0 ↔ G.nu t v d = 0 := fun d => by
    rw [hD d, ← mem_Ttan_iff hn hsep ht hp hpt.2.2.1 d]; rfl
  exact ⟨⟨ρ₀, hρ0, ht, hi, hrel, hiii, hiv.2, hv', A, hA, u, D, hD'⟩⟩

namespace GoodPt

variable (Q : GoodPt G T t v)

theorem ωth_eq (z p : Idx m₁ m₂ m₃ → ℂ) : G.ωth T t v Q.ρ₀ z p = tri (T.tauExp t) (G.y t v) z p / t := by
  rw [FocalChart.ωth, theta_eq, Q.νy]; simp [det3]

theorem ωth_K (z : Idx m₁ m₂ m₃ → ℂ) {k : Idx m₁ m₂ m₃ → ℂ} (hk : k ∈ G.Kker T t v) :
    G.ωth T t v Q.ρ₀ z k = 0 := by
  rw [Q.ωth_eq, (alt3_tauExp T t).h23, (mem_Kker_iff G T t v k).1 hk]; simp

/-- the unsymmetrized forms -/
def Bt (p q h h' : Idx m₁ m₂ m₃ → ℂ) : ℂ := G.ωth T t v Q.ρ₀ (Q.A h p) (Q.A h' q)

theorem Bt_eq_theta {p q h h' : Idx m₁ m₂ m₃ → ℂ} (hh : h ∈ G.Kker T t v) :
    Q.Bt p q h h' = G.theta T t v Q.ρ₀ h p (Q.A h' q) := Q.hA h hh p _

theorem Bt_eq_theta' {p q h h' : Idx m₁ m₂ m₃ → ℂ} (hh' : h' ∈ G.Kker T t v) :
    Q.Bt p q h h' = -G.theta T t v Q.ρ₀ h' q (Q.A h p) := by
  rw [Bt, ωth_skew, Q.hA h' hh' q _]

theorem ωth_sub_left (a b z : Idx m₁ m₂ m₃ → ℂ) :
    G.ωth T t v Q.ρ₀ (a - b) z = G.ωth T t v Q.ρ₀ a z - G.ωth T t v Q.ρ₀ b z := by
  rw [Q.ωth_eq, Q.ωth_eq, Q.ωth_eq, map_sub, LinearMap.sub_apply, sub_div]

theorem theta_sub3 (h p a b : Idx m₁ m₂ m₃ → ℂ) :
    G.theta T t v Q.ρ₀ h p (a - b) = G.theta T t v Q.ρ₀ h p a - G.theta T t v Q.ρ₀ h p b := by
  rw [sub_eq_add_neg, theta_add3, show -b = (-1 : ℂ) • b by simp, theta_smul3]; ring

/-- any representing values give the same pairing -/
theorem Bt_indep {p q h h' : Idx m₁ m₂ m₃ → ℂ} (hh : h ∈ G.Kker T t v)
    {a a' : Idx m₁ m₂ m₃ → ℂ} (ha : ∀ z, G.ωth T t v Q.ρ₀ a z = G.theta T t v Q.ρ₀ h p z)
    (ha' : ∀ z, G.ωth T t v Q.ρ₀ a' z = G.theta T t v Q.ρ₀ h' q z) (hh' : h' ∈ G.Kker T t v) :
    G.ωth T t v Q.ρ₀ a a' = Q.Bt p q h h' := by
  have hk : a' - Q.A h' q ∈ G.Kker T t v := (Q.rad _).1 fun z => by
    rw [Q.ωth_sub_left, ha', Q.hA h' hh' q z, sub_self]
  have h0 : G.theta T t v Q.ρ₀ h p (a' - Q.A h' q) = 0 := by
    rw [theta_cyc Q.ρ₀ (a' - Q.A h' q) h p, Q.iii _ hk h hh]
  rw [ha, Q.Bt_eq_theta hh, ← sub_eq_zero, ← Q.theta_sub3, h0]

/-- `T`-responses -/
theorem tresp {p h : Idx m₁ m₂ m₃ → ℂ} (hh : h ∈ G.Kker T t v) :
    Q.D.TResp_Q (tri (T.tauExp t) p h) (-Q.A h p) := by
  intro c hc
  have hνc : G.nu t v c = 0 := (Q.hD c).1 hc
  have h1 := Q.hA h hh p c
  rw [Q.ωth_eq, theta_eq, hνc] at h1
  have h2 : tri (T.tauExp t) (G.y t v) (Q.A h p) c = tri (T.tauExp t) h p c := by
    have h3 : det3 (G.nu t v h) (G.nu t v p) 0 = 0 := by simp [det3]
    rw [h3, mul_zero, sub_zero] at h1
    field_simp [Q.ht] at h1
    exact h1
  rw [map_neg, LinearMap.neg_apply, h2, (alt3_tauExp T t).h12]; ring

theorem pair_A (p q h h' : Idx m₁ m₂ m₃ → ℂ) :
    tri (T.tauExp t) (G.y t v) (-Q.A h p) (-Q.A h' q) = t * Q.Bt p q h h' := by
  rw [Bt, Q.ωth_eq]
  simp only [map_neg, LinearMap.neg_apply, neg_neg]
  field_simp [Q.ht]

theorem tau_vanish_H {p h h₀ : Idx m₁ m₂ m₃ → ℂ} (hh : h ∈ G.Kker T t v)
    (hh₀ : tri (T.tauExp t) (G.y t v) h₀ = 0) (hN : nrm (tri (T.tauExp t)) Q.u h₀ = 0) :
    tri (T.tauExp t) p h h₀ = 0 := by
  have hA := alt3_tauExp T t
  rw [← hA.cyc, hA.h12, Q.D.kill hh₀ hN ((mem_Kker_iff G T t v h).1 hh) p, neg_zero]

/-- no pole: `τ(w, νp, νq) = 0` for `p, q` in one list -/
theorem no_pole {w : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ G.Kker T t v) {i : Fin 3} {p q : Idx m₁ m₂ m₃ → ℂ}
    (hp : p ∈ (onList i : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) (hq : q ∈ (onList i : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) :
    tri (T.tauExp t) w (Q.D.nu p) (Q.D.nu q) = 0 := by
  have hνnu : ∀ d, G.nu t v (Q.D.nu d) = G.nu t v d := fun d => by
    have h1 := (Q.hD _).1 (Q.D.nrm_sub_nu d)
    rw [← nuL_apply_Q, map_sub, sub_eq_zero] at h1
    exact h1.symm
  have hKn : ∀ d, Q.D.nu d ∈ G.Kker T t v := fun d => (mem_Kker_iff G T t v _).2 (Q.D.ker_nu d)
  have := Q.rel w (Q.D.nu p) (hKn p) (Q.D.nu q) (hKn q)
  rw [tau3_eq_tri, det3_eq, hνnu, hνnu, det3_onList (i := i) _ (fun j hj => nu_onList_ne (Ne.symm hj) hp)
    (fun j hj => nu_onList_ne (Ne.symm hj) hq), mul_zero] at this
  exact this

end GoodPt

end S3Q
