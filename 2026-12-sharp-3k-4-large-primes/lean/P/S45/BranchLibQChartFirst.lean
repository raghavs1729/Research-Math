import P.S45.BranchLibQBase
import P.S45.BranchLibQChartHess

/-!
# B3.7 (3), first identity (w2-a6.tex Lemma `w2-central`(d), "First identity")

At a good point with identity (2) and lifts `v_j` satisfying identity (1):
`Θ_i(P_i v_j, ·) = Θ_i(P_i v_k, ·) = 0` for `(i, j, k)` cyclic (`GoodPt.first_identity`), and consequently
`Θ_i(g, ·) = 0` for every `g ∈ K` with `ν_i g = 0` (`GoodPt.theta_kill`).
Ingredients: `θ` is tripartite (`theta_same12`, ...), `ν` is listwise (`nu_restr_self`), `Θ(H₀, D) = 0`.
-/

open Matrix Module Circle Fuchs Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ}

theorem altExtend_same {F : Type*} [Field F] (g : Fin m₁ → Fin m₂ → Fin m₃ → F) {u w : Idx m₁ m₂ m₃}
    (h : listOf u = listOf w) (x : Idx m₁ m₂ m₃) : altExtend g u w x = 0 := by
  rcases u with i | j | k <;> rcases w with i' | j' | k' <;> rcases x with a | b | c <;>
    simp_all [altExtend, listOf]

theorem fin3_cover : ∀ i j l x : Fin 3, i ≠ j → i ≠ l → j ≠ l → x = i ∨ x = j ∨ x = l := by decide

variable {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
  {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ}

/-- `τ(t)` is tripartite -/
theorem tri_same12 (t : ℂ) {i : Fin 3} {a b : Idx m₁ m₂ m₃ → ℂ} (ha : a ∈ (onList i : Submodule ℂ _))
    (hb : b ∈ (onList i : Submodule ℂ _)) (c : Idx m₁ m₂ m₃ → ℂ) : tri (T.tauExp t) a b c = 0 := by
  simp only [tri_apply, dotProduct, mulVec, contract]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : listOf x = i
  · rw [Finset.sum_eq_zero, mul_zero]
    intro y _
    rw [Finset.sum_eq_zero, zero_mul]
    intro z _
    by_cases hz : listOf z = i
    · rw [Trio.tauExp, altExtend_same _ (hz.trans hx.symm), mul_zero]
    · rw [ha z hz, zero_mul]
  · rw [hb x hx, zero_mul]

theorem theta_same12 (ρ : ℂ) {i : Fin 3} {a b : Idx m₁ m₂ m₃ → ℂ} (ha : a ∈ (onList i : Submodule ℂ _))
    (hb : b ∈ (onList i : Submodule ℂ _)) (c : Idx m₁ m₂ m₃ → ℂ) : G.theta T t v ρ a b c = 0 := by
  rw [theta_eq, tri_same12 t ha hb, det3_cyc (G.nu t v c) (G.nu t v a) (G.nu t v b),
    det3_onList _ (fun j hj => nu_onList_ne (Ne.symm hj) ha) (fun j hj => nu_onList_ne (Ne.symm hj) hb)]
  simp

theorem theta_same13 (ρ : ℂ) {i : Fin 3} {a c : Idx m₁ m₂ m₃ → ℂ} (ha : a ∈ (onList i : Submodule ℂ _))
    (b : Idx m₁ m₂ m₃ → ℂ) (hc : c ∈ (onList i : Submodule ℂ _)) : G.theta T t v ρ a b c = 0 := by
  rw [← neg_neg (G.theta T t v ρ a b c), ← theta_swap23, theta_same12 ρ ha hc, neg_zero]

theorem theta_same23 (ρ : ℂ) {i : Fin 3} (a : Idx m₁ m₂ m₃ → ℂ) {b c : Idx m₁ m₂ m₃ → ℂ}
    (hb : b ∈ (onList i : Submodule ℂ _)) (hc : c ∈ (onList i : Submodule ℂ _)) : G.theta T t v ρ a b c = 0 := by
  rw [← theta_cyc, theta_same12 ρ hb hc]

theorem restr_decomp {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (z : Idx m₁ m₂ m₃ → ℂ) :
    z = restr i z + restr j z + restr l z := by
  funext a
  simp only [Pi.add_apply, restr]
  rcases fin3_cover i j l (listOf a) hij hil hjl with h | h | h
  · simp [h, hij, hil]
  · simp [h, Ne.symm hij, hjl]
  · simp [h, Ne.symm hil, Ne.symm hjl]

/-- middle argument on list `i` -/
theorem theta_mid (ρ : ℂ) {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (a : Idx m₁ m₂ m₃ → ℂ)
    {b : Idx m₁ m₂ m₃ → ℂ} (hb : b ∈ (onList i : Submodule ℂ _)) (c : Idx m₁ m₂ m₃ → ℂ) :
    G.theta T t v ρ a b c = G.theta T t v ρ (restr j a) b (restr l c) + G.theta T t v ρ (restr l a) b (restr j c) := by
  have ea := restr_decomp hij hil hjl a
  have ec := restr_decomp hij hil hjl c
  calc G.theta T t v ρ a b c = G.theta T t v ρ (restr i a + restr j a + restr l a) b (restr i c + restr j c + restr l c) := by rw [← ea, ← ec]
    _ = _ := by
      simp only [theta_add1, theta_add3, theta_same12 ρ (restr_onList i a) hb,
        theta_same23 ρ _ hb (restr_onList i c), theta_same13 ρ (restr_onList j a) _ (restr_onList j c),
        theta_same13 ρ (restr_onList l a) _ (restr_onList l c)]
      ring

/-- third argument on list `l` -/
theorem theta_third (ρ : ℂ) {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) (a b : Idx m₁ m₂ m₃ → ℂ)
    {c : Idx m₁ m₂ m₃ → ℂ} (hc : c ∈ (onList l : Submodule ℂ _)) :
    G.theta T t v ρ a b c = G.theta T t v ρ (restr i a) (restr j b) c + G.theta T t v ρ (restr j a) (restr i b) c := by
  have ea := restr_decomp hij hil hjl a
  have eb := restr_decomp hij hil hjl b
  calc G.theta T t v ρ a b c = G.theta T t v ρ (restr i a + restr j a + restr l a) (restr i b + restr j b + restr l b) c := by rw [← ea, ← eb]
    _ = _ := by
      simp only [theta_add1, theta_add2, theta_same13 ρ (restr_onList l a) _ hc,
        theta_same23 ρ _ (restr_onList l b) hc, theta_same12 ρ (restr_onList i a) (restr_onList i b),
        theta_same12 ρ (restr_onList j a) (restr_onList j b)]
      ring

/-! ### `ν` and `projL` are listwise -/

theorem listSum_restr (i : Fin 3) (z : Idx m₁ m₂ m₃ → ℂ) : listSum i (restr i z) = listSum i z := by
  show ∑ a ∈ Finset.univ.filter (fun a => listOf a = i), restr i z a =
    ∑ a ∈ Finset.univ.filter (fun a => listOf a = i), z a
  exact Finset.sum_congr rfl fun a ha => by simp [restr, (Finset.mem_filter.1 ha).2]

theorem projL_restr (i : Fin 3) (z : Idx m₁ m₂ m₃ → ℂ) :
    FocalChart.projL i (restr i z) = FocalChart.projL i z := by
  funext a
  simp only [FocalChart.projL, listSum_restr]
  split_ifs with h
  · simp [restr, h]
  · rfl

theorem projL_onList (i : Fin 3) (z : Idx m₁ m₂ m₃ → ℂ) :
    FocalChart.projL i z ∈ (onList i : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := fun a ha => by
  simp [FocalChart.projL, ha]

theorem restr_of_onList {i : Fin 3} {z : Idx m₁ m₂ m₃ → ℂ} (hz : z ∈ (onList i : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ))) :
    restr i z = z := by
  funext a
  by_cases h : listOf a = i
  · simp [restr, h]
  · simp [restr, h, hz a h]

theorem nu_restr_self (i : Fin 3) (z : Idx m₁ m₂ m₃ → ℂ) : G.nu t v (restr i z) i = G.nu t v z i := by
  simp only [FocalChart.nu, listSum_restr, projL_restr]

theorem nu_restr_eq_zero {i : Fin 3} {z : Idx m₁ m₂ m₃ → ℂ} (hz : G.nu t v z i = 0) : G.nu t v (restr i z) = 0 := by
  funext c
  by_cases h : c = i
  · subst h; rw [nu_restr_self, hz]; rfl
  · exact nu_onList_ne (Ne.symm h) (restr_onList i z)

theorem Theta_restr (ρ : ℂ) (i : Fin 3) (z p : Idx m₁ m₂ m₃ → ℂ) :
    G.Theta t v ρ i (restr i z) p = G.Theta t v ρ i z p := by
  simp only [FocalChart.Theta, projL_restr]

theorem Theta_add (ρ : ℂ) (i : Fin 3) (z z' p : Idx m₁ m₂ m₃ → ℂ) :
    G.Theta t v ρ i (z + z') p = G.Theta t v ρ i z p + G.Theta t v ρ i z' p := by
  simp only [FocalChart.Theta, projL_add, map_add]; rw [← mul_add]; rfl

theorem Theta_smul (ρ : ℂ) (i : Fin 3) (c : ℂ) (z p : Idx m₁ m₂ m₃ → ℂ) :
    G.Theta t v ρ i (c • z) p = c * G.Theta t v ρ i z p := by
  simp only [FocalChart.Theta, projL_smul, map_smul]; rw [mul_left_comm]; rfl

/-- `Θ_i(z, ·)` vanishes once it vanishes on `T ∩ D_i` -/
theorem Theta_ext (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) (hsep : Sep G) (hpt : G.Pt t v)
    (ρ : ℂ) (i : Fin 3) {z : Idx m₁ m₂ m₃ → ℂ}
    (h : ∀ p, G.nu t v p = 0 → p ∈ (onList i : Submodule ℂ _) → G.Theta t v ρ i z p = 0) :
    ∀ p, G.Theta t v ρ i z p = 0 := by
  intro p
  have hvs : v ∈ slice G t := pt_mem_box G hpt
  have hw := projL_mem_E hn i p
  have hT : G.nu t v (tg G t v (FocalChart.projL i p)) = 0 :=
    nu_tg hn hsep (differentiableAt_p hG hvs) hpt.2.2.1 hw
  have := h _ (nu_restr_eq_zero (congrFun hT i)) (restr_onList i _)
  rwa [FocalChart.Theta, projL_restr, projL_tg hn hw, restr_of_onList (projL_onList i p)] at this

end S3Q

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
  {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ}

namespace GoodPt

variable (Q : GoodPt G T t v)

theorem Kker_add {a b : Idx m₁ m₂ m₃ → ℂ} (ha : a ∈ G.Kker T t v) (hb : b ∈ G.Kker T t v) :
    a + b ∈ G.Kker T t v := by
  rw [mem_Kker_iff] at *; rw [map_add, ha, hb, add_zero]

theorem Kker_smul (c : ℂ) {a : Idx m₁ m₂ m₃ → ℂ} (ha : a ∈ G.Kker T t v) : c • a ∈ G.Kker T t v := by
  rw [mem_Kker_iff] at *; rw [map_smul, ha, smul_zero]

theorem Kker_sub {a b : Idx m₁ m₂ m₃ → ℂ} (ha : a ∈ G.Kker T t v) (hb : b ∈ G.Kker T t v) :
    a - b ∈ G.Kker T t v := by
  rw [mem_Kker_iff] at *; rw [map_sub, ha, hb, sub_zero]

theorem ωth_K_left {k : Idx m₁ m₂ m₃ → ℂ} (hk : k ∈ G.Kker T t v) (z : Idx m₁ m₂ m₃ → ℂ) :
    G.ωth T t v Q.ρ₀ k z = 0 := (Q.rad k).2 hk z

theorem ωth_add_left (a b z : Idx m₁ m₂ m₃ → ℂ) :
    G.ωth T t v Q.ρ₀ (a + b) z = G.ωth T t v Q.ρ₀ a z + G.ωth T t v Q.ρ₀ b z := by
  rw [Q.ωth_eq, Q.ωth_eq, Q.ωth_eq, map_add, LinearMap.add_apply, add_div]

theorem ωth_smul_left (c : ℂ) (a z : Idx m₁ m₂ m₃ → ℂ) :
    G.ωth T t v Q.ρ₀ (c • a) z = c * G.ωth T t v Q.ρ₀ a z := by
  rw [Q.ωth_eq, Q.ωth_eq, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_div_assoc]

theorem ωth_sub_right (a z z' : Idx m₁ m₂ m₃ → ℂ) :
    G.ωth T t v Q.ρ₀ a (z - z') = G.ωth T t v Q.ρ₀ a z - G.ωth T t v Q.ρ₀ a z' := by
  rw [Q.ωth_eq, Q.ωth_eq, Q.ωth_eq, map_sub, sub_div]

theorem ωth_add_right (a z z' : Idx m₁ m₂ m₃ → ℂ) :
    G.ωth T t v Q.ρ₀ a (z + z') = G.ωth T t v Q.ρ₀ a z + G.ωth T t v Q.ρ₀ a z' := by
  rw [Q.ωth_eq, Q.ωth_eq, Q.ωth_eq, map_add, add_div]

theorem ωth_smul_right (c : ℂ) (a z : Idx m₁ m₂ m₃ → ℂ) :
    G.ωth T t v Q.ρ₀ a (c • z) = c * G.ωth T t v Q.ρ₀ a z := by
  rw [Q.ωth_eq, Q.ωth_eq, map_smul, smul_eq_mul, mul_div_assoc]

include Q in
theorem y_mem_K : G.y t v ∈ G.Kker T t v := (Q.rad _).1 fun p => by
  have h := theta_swap12 (G := G) (T := T) (t := t) (v := v) Q.ρ₀ (G.y t v) (G.y t v) p
  rw [FocalChart.ωth]; linear_combination h / 2

theorem rep_K {g : Idx m₁ m₂ m₃ → ℂ} (hg : g ∈ G.Kker T t v) {A : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)}
    (hA : G.Represents T t v Q.ρ₀ g A) {k : Idx m₁ m₂ m₃ → ℂ} (hk : k ∈ G.Kker T t v) : A k ∈ G.Kker T t v :=
  (Q.rad _).1 fun p => by rw [hA, Q.iii g hg k hk p]

theorem rep_sa {g : Idx m₁ m₂ m₃ → ℂ} {A : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)}
    (hA : G.Represents T t v Q.ρ₀ g A) (z p : Idx m₁ m₂ m₃ → ℂ) :
    G.ωth T t v Q.ρ₀ (A z) p = G.ωth T t v Q.ρ₀ z (A p) := by
  rw [hA, ωth_skew Q.ρ₀ z (A p), hA, theta_swap23]

theorem rep_congr {g : Idx m₁ m₂ m₃ → ℂ} (hg : g ∈ G.Kker T t v) {A : (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)}
    (hA : G.Represents T t v Q.ρ₀ g A) {z z' : Idx m₁ m₂ m₃ → ℂ} (hzz : z - z' ∈ G.Kker T t v) :
    A z - A z' ∈ G.Kker T t v := by
  rw [← map_sub]; exact Q.rep_K hg hA hzz

/-- decomposition `q = q_T + Σ ν_a(q) v_a` -/
theorem decompT {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} (hνvs : ∀ j, G.nu t v (vs j) = Pi.single j 1)
    (q : Idx m₁ m₂ m₃ → ℂ) : G.nu t v (q - ∑ a, G.nu t v q a • vs a) = 0 := by
  have : G.nu t v (∑ a, G.nu t v q a • vs a) = G.nu t v q := by
    rw [← nuL_apply_Q, map_sum]
    simp only [map_smul, nuL_apply_Q, hνvs]
    funext c
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← nuL_apply_Q, map_sub, nuL_apply_Q, nuL_apply_Q, this, sub_self]

theorem sumK {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} (hvs : ∀ j, vs j ∈ G.Kker T t v) (c : Fin 3 → ℂ) :
    ∑ a, c a • vs a ∈ G.Kker T t v := by
  rw [mem_Kker_iff, map_sum]
  simp only [map_smul, (mem_Kker_iff _ _ _ _ _).1 (hvs _), smul_zero, Finset.sum_const_zero]

/-- `ω(X, ·) = 0` once it vanishes on `T` -/
theorem ωth_ext {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} (hvs : ∀ j, vs j ∈ G.Kker T t v)
    (hνvs : ∀ j, G.nu t v (vs j) = Pi.single j 1) {X : Idx m₁ m₂ m₃ → ℂ}
    (h : ∀ q, G.nu t v q = 0 → G.ωth T t v Q.ρ₀ X q = 0) : ∀ q, G.ωth T t v Q.ρ₀ X q = 0 := by
  intro q
  have e : q = (q - ∑ a, G.nu t v q a • vs a) + ∑ a, G.nu t v q a • vs a := by abel
  rw [e, Q.ωth_add_right, h _ (decompT hνvs q), Q.ωth_K _ (sumK hvs _), add_zero]

end GoodPt

theorem det3_single_cyc (i : Fin 3) (x : Fin 3 → ℂ) :
    det3 (Pi.single (i + 1) 1) (Pi.single (i + 2) 1) x = x i := by
  fin_cases i <;> simp [det3, Pi.single_apply] <;> decide

/-- identity (2) at a point, in form -/
def Hess2 (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ) : Prop :=
  ∀ h ∈ G.Kker T t v, ∀ l ∈ G.Kker T t v, ∀ Ah Al,
    G.Represents T t v ρ h Ah → G.Represents T t v ρ l Al →
    ∀ z ∈ G.Ttan t v, ∀ p ∈ G.Ttan t v,
      G.ωth T t v ρ (Ah (Al z) - Al (Ah z)) p =
        FocalChart.det3 (G.nu t v h) (G.nu t v l) (fun i => G.Theta t v ρ i z p)

/-- identity (1) for given lifts, in form -/
def Ident1 (G : FocalChart m₁ m₂ m₃) (T : Trio m₁ m₂ m₃) (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ) (ρ : ℂ)
    (vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ) : Prop :=
  ∀ (A : Fin 3 → (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)),
    (∀ j, G.Represents T t v ρ (vs j) (A j)) →
    ∀ (i : Fin 3) (p q : Idx m₁ m₂ m₃ → ℂ), p ∈ onList i → q ∈ onList i → ∀ j k,
      G.ωth T t v ρ (A j p) (A k q) = -G.ωth T t v ρ (A k p) (A j q)

namespace GoodPt

variable (Q : GoodPt G T t v)

/-- `Θ(H₀, D) = 0` (consequence of (2)) -/
theorem Theta_H0 (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) (hsep : Sep G) (hpt : G.Pt t v)
    (H2 : Hess2 G T t v Q.ρ₀) {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} (hvs : ∀ j, vs j ∈ G.Kker T t v)
    (hνvs : ∀ j, G.nu t v (vs j) = Pi.single j 1) {z : Idx m₁ m₂ m₃ → ℂ} (hz : z ∈ G.Kker T t v)
    (hνz : G.nu t v z = 0) (i : Fin 3) (p : Idx m₁ m₂ m₃ → ℂ) : G.Theta t v Q.ρ₀ i z p = 0 := by
  refine Theta_ext hn hG hsep hpt Q.ρ₀ i (fun p hp _ => ?_) p
  have h := H2 (vs (i + 1)) (hvs _) (vs (i + 2)) (hvs _) _ _ (Q.hA _ (hvs (i + 1))) (Q.hA _ (hvs (i + 2)))
    z hνz p hp
  rw [Q.ωth_K_left (Kker_sub (Q.rep_K (hvs _) (Q.hA _ (hvs _)) (Q.rep_K (hvs _) (Q.hA _ (hvs _)) hz))
    (Q.rep_K (hvs _) (Q.hA _ (hvs _)) (Q.rep_K (hvs _) (Q.hA _ (hvs _)) hz))), hνvs, hνvs, det3_eq,
    det3_single_cyc] at h
  exact h.symm

theorem tri_ne {i j k : Fin 3} (hj : j = i + 1) (hk : k = i + 2) : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  subst hj hk; fin_cases i <;> decide

set_option maxHeartbeats 800000 in
/-- **B3.7 (3), first identity** at a good point -/
theorem first_identity (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) (hsep : Sep G) (hpt : G.Pt t v)
    (H2 : Hess2 G T t v Q.ρ₀) {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} (hvs : ∀ j, vs j ∈ G.Kker T t v)
    (hνvs : ∀ j, G.nu t v (vs j) = Pi.single j 1) (h1 : Ident1 G T t v Q.ρ₀ vs)
    (A : Fin 3 → (Idx m₁ m₂ m₃ → ℂ) →ₗ[ℂ] (Idx m₁ m₂ m₃ → ℂ)) (hA : ∀ j, G.Represents T t v Q.ρ₀ (vs j) (A j))
    (i j k : Fin 3) (hj : j = i + 1) (hk : k = i + 2) :
    (∀ p, G.Theta t v Q.ρ₀ i (restr i (vs j)) p = 0) ∧ (∀ p, G.Theta t v Q.ρ₀ i (restr i (vs k)) p = 0) := by
  obtain ⟨hij, hik, hjk⟩ := tri_ne hj hk
  have hyK := Q.y_mem_K
  set y := G.y t v
  -- `ω(B_i z, p) = Θ_i(z, p)` on `T`
  have hB : ∀ z, G.nu t v z = 0 → ∀ p, G.nu t v p = 0 →
      G.ωth T t v Q.ρ₀ (A j (A k z) - A k (A j z)) p = G.Theta t v Q.ρ₀ i z p := by
    intro z hz p hp
    have h := H2 (vs j) (hvs j) (vs k) (hvs k) (A j) (A k) (hA j) (hA k) z hz p hp
    rw [hνvs, hνvs, det3_eq, hj, hk, det3_single_cyc] at h
    rw [hj, hk]; exact h
  -- Step A: `A_g (P_i y) ≡ P_i g`
  have stepA : ∀ g ∈ G.Kker T t v, ∀ p, G.theta T t v Q.ρ₀ g (restr i y) p = G.theta T t v Q.ρ₀ y (restr i g) p := by
    intro g hg p
    rw [theta_mid Q.ρ₀ hij hik hjk g (restr_onList i y) p, theta_mid Q.ρ₀ hij hik hjk y (restr_onList i g) p]
    have e1 := Q.iii y hyK g hg (restr k p)
    have e1' := theta_third (G := G) (T := T) (t := t) (v := v) Q.ρ₀ hij hik hjk y g (restr_onList k p)
    have e2' := theta_third (G := G) (T := T) (t := t) (v := v) Q.ρ₀ hik hij hjk.symm y g (restr_onList j p)
    have e2 := Q.iii y hyK g hg (restr j p)
    have s1 := theta_swap12 (G := G) (T := T) (t := t) (v := v) Q.ρ₀ (restr i y) (restr j g) (restr k p)
    have s2 := theta_swap12 (G := G) (T := T) (t := t) (v := v) Q.ρ₀ (restr i y) (restr k g) (restr j p)
    linear_combination (-1 : ℂ) * e1 + e1' - e2 + e2' + s1 + s2
  have stepA' : ∀ g ∈ G.Kker T t v, ∀ Ag, G.Represents T t v Q.ρ₀ g Ag → Ag (restr i y) - restr i g ∈ G.Kker T t v :=
    fun g hg Ag hAg => (Q.rad _).1 fun p => by
      rw [Q.ωth_sub_left, hAg, FocalChart.ωth, stepA g hg p, sub_self]
  -- Step B
  have hPyT : G.nu t v (restr i y) = 0 := nu_restr_eq_zero (congrFun Q.νy i)
  have hΘPy : ∀ p, G.Theta t v Q.ρ₀ i (restr i y) p = 0 := fun p => by
    rw [Theta_restr]; exact Q.Theta_H0 hn hG hsep hpt H2 hvs hνvs hyK Q.νy i p
  -- Step C
  have stepC : ∀ q, G.ωth T t v Q.ρ₀ (A j (A k (restr i y)) - A k (A j (restr i y))) q = 0 :=
    Q.ωth_ext hvs hνvs fun q hq => by rw [hB _ hPyT q hq, hΘPy]
  have star : ∀ q, G.ωth T t v Q.ρ₀ (A j (restr i (vs k))) q = G.ωth T t v Q.ρ₀ (A k (restr i (vs j))) q := by
    intro q
    have k1 := Q.ωth_K_left (Q.rep_congr (hvs j) (hA j) (stepA' (vs k) (hvs k) (A k) (hA k))) q
    have k2 := Q.ωth_K_left (Q.rep_congr (hvs k) (hA k) (stepA' (vs j) (hvs j) (A j) (hA j))) q
    rw [Q.ωth_sub_left] at k1 k2
    have := stepC q
    rw [Q.ωth_sub_left] at this
    linear_combination this - k1 + k2
  -- Step D
  have hT : ∀ m, m ≠ i → G.nu t v (restr i (vs m)) = 0 := fun m hm =>
    nu_restr_eq_zero (by rw [hνvs]; exact Pi.single_eq_of_ne' hm _)
  have stepD : ∀ p q, G.nu t v p = 0 → G.nu t v q = 0 → p ∈ (onList i : Submodule ℂ _) →
      q ∈ (onList i : Submodule ℂ _) →
      G.Theta t v Q.ρ₀ i p q = -2 * G.ωth T t v Q.ρ₀ (A j p) (A k q) := by
    intro p q hp hq hpi hqi
    rw [← hB p hp q hq, Q.ωth_sub_left, Q.rep_sa (hA j) (A k p) q, Q.rep_sa (hA k) (A j p) q,
      h1 A hA i p q hpi hqi k j]
    ring
  have zero : ∀ m p q, p ∈ (onList i : Submodule ℂ _) → q ∈ (onList i : Submodule ℂ _) →
      G.ωth T t v Q.ρ₀ (A m p) (A m q) = 0 := fun m p q hp hq => by
    have := h1 A hA i p q hp hq m m; linear_combination this / 2
  constructor
  · refine Theta_ext hn hG hsep hpt Q.ρ₀ i fun p hp hpi => ?_
    have s := star (A j p)
    rw [zero j _ _ (restr_onList i _) hpi, h1 A hA i _ _ (restr_onList i _) hpi k j] at s
    rw [stepD _ _ (hT j hij.symm) hp (restr_onList i _) hpi]
    linear_combination (-2 : ℂ) * s
  · refine Theta_ext hn hG hsep hpt Q.ρ₀ i fun p hp hpi => ?_
    have s := star (A k p)
    rw [zero k _ _ (restr_onList i _) hpi] at s
    rw [stepD _ _ (hT k hik.symm) hp (restr_onList i _) hpi]
    linear_combination (-2 : ℂ) * s

/-- consequence: `Θ_i(g, ·) = 0` for `g ∈ K` with `ν_i g = 0` -/
theorem theta_kill (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) (hsep : Sep G) (hpt : G.Pt t v)
    (H2 : Hess2 G T t v Q.ρ₀) {vs : Fin 3 → Idx m₁ m₂ m₃ → ℂ} (hvs : ∀ j, vs j ∈ G.Kker T t v)
    (hνvs : ∀ j, G.nu t v (vs j) = Pi.single j 1) (h1 : Ident1 G T t v Q.ρ₀ vs) (i : Fin 3)
    {g : Idx m₁ m₂ m₃ → ℂ} (hg : g ∈ G.Kker T t v) (hgi : G.nu t v g i = 0) (p : Idx m₁ m₂ m₃ → ℂ) :
    G.Theta t v Q.ρ₀ i g p = 0 := by
  obtain ⟨hij, hik, hjk⟩ := tri_ne (i := i) rfl rfl
  obtain ⟨F1, F2⟩ := Q.first_identity hn hG hsep hpt H2 hvs hνvs h1 (fun j => Q.A (vs j)) (fun j => Q.hA _ (hvs j))
    i (i + 1) (i + 2) rfl rfl
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = G.nu t v g (i + 1) := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2, c2 = G.nu t v g (i + 2) := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g', g' = g - c1 • vs (i + 1) - c2 • vs (i + 2) := ⟨_, rfl⟩
  have hg'K : g' ∈ G.Kker T t v := by
    rw [hg']; exact Kker_sub (Kker_sub hg (Kker_smul _ (hvs _))) (Kker_smul _ (hvs _))
  have hν' : G.nu t v g' = G.nu t v g - c1 • Pi.single (i + 1) 1 - c2 • Pi.single (i + 2) 1 := by
    rw [hg', ← nuL_apply_Q, map_sub, map_sub, map_smul, map_smul, nuL_apply_Q, nuL_apply_Q, nuL_apply_Q, hνvs, hνvs]
  have hg'ν : G.nu t v g' = 0 := by
    rw [hν']
    funext c
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rcases fin3_cover i (i + 1) (i + 2) c hij hik hjk with h | h | h <;> subst h
    · rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hik, hgi]; ring
    · rw [Pi.single_eq_same, Pi.single_eq_of_ne hjk, hc1]; ring
    · rw [Pi.single_eq_same, Pi.single_eq_of_ne hjk.symm, hc2]; ring
  have e : g = g' + c1 • vs (i + 1) + c2 • vs (i + 2) := by rw [hg']; abel
  rw [e, Theta_add, Theta_add, Theta_smul, Theta_smul, Q.Theta_H0 hn hG hsep hpt H2 hvs hνvs hg'K hg'ν,
    ← Theta_restr, ← Theta_restr _ _ (vs (i + 2)), F1, F2]
  ring

end GoodPt

end S3Q
