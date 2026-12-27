import P.S45.BranchLibQBase
import P.S3.PencilPole
import P.S45.BranchLibQBdTransfer

/-!
# The list images of the normal map are lines (B3.3, conclusion)

w2-a6.tex Lemma `w2-product`, "Conclusion"; focalpole.md l.82–97. At a rank-drop point `y` of `L_t`
(rank `2k`) with normal data `ũ`, if a combination of second forms with directions in one list each has
a nonzero minor of order `b_E` on `H₀` and `b_D ≤ b_E`, then `τ(w, νp, νq) = 0` for all `w ∈ U` and all
`p, q` in one list (`residue_eq_zero`): otherwise the pole along `y + s w` gives a point of maximal rank
at which a combination of second forms has rank at least `b_E + 1`.
-/

open Matrix Module Circle Filter Topology

noncomputable section

namespace S3Q
open S3

variable {m₁ m₂ m₃ : ℕ} (T : Trio m₁ m₂ m₃)

theorem alt3_tauExp (t : ℂ) : Alt3 (tri (T.tauExp t)) :=
  ⟨fun a b c => tri_altExtend_swap12 _ a b c, fun a b c => tri_altExtend_swap23 _ a b c⟩

theorem finrank_ker_add_rank (t : ℂ) (y : Idx m₁ m₂ m₃ → ℂ) :
    finrank ℂ (LinearMap.ker (tri (T.tauExp t) y)) + (T.Lt t y).rank = Fintype.card (Idx m₁ m₂ m₃) := by
  have h := LinearMap.finrank_range_add_finrank_ker (tri (T.tauExp t) y)
  rw [Trio.tri_eq_toLin, Claim4.finrank_range_toLinearMap₂', Module.finrank_pi] at h
  rw [Trio.tri_eq_toLin, add_comm]; exact h

/-- `gram_le_bDs_exp` for arbitrary finite index types -/
theorem gram_le_bDs_exp' {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι] (t : ℂ)
    {x : Idx m₁ m₂ m₃ → ℂ} (hx : (T.Lt t x).rank = twoR T) (l : m → Fin 3)
    (p q : m → Idx m₁ m₂ m₃ → ℂ) (hp : ∀ a, p a ∈ onList (l a)) (hq : ∀ a, q a ∈ onList (l a))
    (coef : m → ℂ) (h h' : ι → Idx m₁ m₂ m₃ → ℂ)
    (hh : ∀ i, tri (T.tauExp t) x (h i) = 0) (hh' : ∀ i, tri (T.tauExp t) x (h' i) = 0)
    (ρ ρ' : m → ι → Idx m₁ m₂ m₃ → ℂ)
    (hρ : ∀ a i, tri (T.tauExp t) x (ρ a i) = tri (T.tauExp t) (p a) (h i))
    (hρ' : ∀ a i, tri (T.tauExp t) x (ρ' a i) = tri (T.tauExp t) (q a) (h' i))
    (hdet : (Matrix.of fun i j => ∑ a, coef a * tri (T.tauExp t) x (ρ a i) (ρ' a j)).det ≠ 0) :
    Fintype.card ι ≤ bDs T := by
  set em := (Fintype.equivFin m).symm
  set ei := (Fintype.equivFin ι).symm
  refine gram_le_bDs_exp T t hx (l ∘ em) (p ∘ em) (q ∘ em) (fun a => hp _) (fun a => hq _) (coef ∘ em)
    (h ∘ ei) (h' ∘ ei) (fun i => hh _) (fun i => hh' _) (fun a i => ρ (em a) (ei i))
    (fun a i => ρ' (em a) (ei i)) (fun a i => hρ _ _) (fun a i => hρ' _ _) ?_
  have e : (Matrix.of fun i j => ∑ a, (coef ∘ em) a * tri (T.tauExp t) x (ρ (em a) (ei i)) (ρ' (em a) (ei j))) =
      (Matrix.of fun i j => ∑ a, coef a * tri (T.tauExp t) x (ρ a i) (ρ' a j)).submatrix ei ei := by
    ext i j
    simp only [Matrix.of_apply, submatrix_apply, Function.comp_apply]
    exact em.sum_comp fun a => coef a * tri (T.tauExp t) x (ρ a (ei i)) (ρ' a (ei j))
  rw [e, det_submatrix_equiv_self]; exact hdet

/-- a response at `y` for a vector of `H₀` exists -/
theorem exists_resp {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {τ : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ} {y : V} {u : Fin 3 → V} (D : NormalData τ y u) (p k : V)
    (hk : τ y k = 0) (hkN : nrm τ u k = 0) : ∃ r, τ y r = τ p k := by
  obtain ⟨n, b, hbN, hb0, hdec⟩ := D.exists_split
  have hb0' : (gramB (τ y) b).det ≠ 0 := hb0
  have hyK : ∀ v k', τ y k' = 0 → τ y v k' = 0 := fun v k' hk' => by rw [D.alt.h23, hk']; simp
  have hkill : ∀ k', τ y k' = 0 → τ p k k' = 0 := fun k' hk' => by rw [← D.alt.cyc, D.kill hk hkN hk']
  refine ⟨resW (τ y) b (τ p k), D.ext_split hdec (fun i => resW_spec hb0' _ i) (fun h hh _ => ?_)
    fun a => ?_⟩
  · rw [hyK _ _ hh, hkill _ hh]
  · rw [hyK _ _ (D.ker_uComb a), hkill _ (D.ker_uComb a)]

/-- **B3.3**: the residue `τ(w, νp, νq)` vanishes for `p, q` in one list -/
theorem residue_eq_zero (hbound : twoR T ≤ twoK T + 2) (hb4 : bDs T ≤ bEs T) {t : ℂ}
    {y : Idx m₁ m₂ m₃ → ℂ} {u : Fin 3 → Idx m₁ m₂ m₃ → ℂ} (D : NormalData (tri (T.tauExp t)) y u)
    (hrank : (T.Lt t y).rank = twoK T) {M : ℕ} (l : Fin M → Fin 3) (P Q : Fin M → Idx m₁ m₂ m₃ → ℂ)
    (hP : ∀ a, P a ∈ onList (l a)) (hQ : ∀ a, Q a ∈ onList (l a)) (coef : Fin M → ℂ)
    (g g' : Fin (bEs T) → Idx m₁ m₂ m₃ → ℂ)
    (hg : ∀ i, tri (T.tauExp t) y (g i) = 0 ∧ nrm (tri (T.tauExp t)) u (g i) = 0)
    (hg' : ∀ i, tri (T.tauExp t) y (g' i) = 0 ∧ nrm (tri (T.tauExp t)) u (g' i) = 0)
    (ρ ρ' : Fin M → Fin (bEs T) → Idx m₁ m₂ m₃ → ℂ)
    (hρ : ∀ a i, tri (T.tauExp t) y (ρ a i) = tri (T.tauExp t) (P a) (g i))
    (hρ' : ∀ a i, tri (T.tauExp t) y (ρ' a i) = tri (T.tauExp t) (Q a) (g' i))
    (hdet : (Matrix.of fun i j => ∑ a, coef a * tri (T.tauExp t) y (ρ a i) (ρ' a j)).det ≠ 0)
    {j : Fin 3} {p q : Idx m₁ m₂ m₃ → ℂ} (hp : p ∈ onList j) (hq : q ∈ onList j) (a₀ : Fin 3 → ℂ) :
    tri (T.tauExp t) (uComb u a₀) (D.nu p) (D.nu q) = 0 := by
  by_contra hne
  set τ := tri (T.tauExp t)
  choose r hr using fun i => exists_resp D p (g i) (hg i).1 (hg i).2
  choose r' hr' using fun i => exists_resp D q (g' i) (hg' i).1 (hg' i).2
  set G₀ : Matrix (Fin (bEs T)) (Fin (bEs T)) ℂ := Matrix.of fun i j => ∑ a, coef a * τ y (ρ a i) (ρ' a j)
  set G₁ : Matrix (Fin (bEs T)) (Fin (bEs T)) ℂ := Matrix.of fun i j => τ y (r i) (r' j)
  set R₀ := ∑ a, coef a * τ (uComb u a₀) (D.nu (P a)) (D.nu (Q a))
  set R₁ := τ (uComb u a₀) (D.nu p) (D.nu q)
  -- choose the coefficient of the new pair
  obtain ⟨c, hc1, hc2⟩ : ∃ c : ℂ, (G₀ + c • G₁).det ≠ 0 ∧ R₀ + c * R₁ ≠ 0 := by
    have h1 : ∀ᶠ c in 𝓝 (0 : ℂ), (G₀ + c • G₁).det ≠ 0 := by
      have hcont : Continuous (fun c : ℂ => (G₀ + c • G₁).det) := by
        refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop
      exact hcont.continuousAt.eventually_ne (by simpa using hdet)
    have h2 : ∀ᶠ c in 𝓝[≠] (0 : ℂ), R₀ + c * R₁ ≠ 0 := by
      by_cases h0 : R₀ = 0
      · filter_upwards [self_mem_nhdsWithin] with c hc
        rw [h0, zero_add]; exact mul_ne_zero hc hne
      · have hcont : Continuous (fun c : ℂ => R₀ + c * R₁) := by fun_prop
        exact (hcont.continuousAt.eventually_ne (by simpa using h0)).filter_mono nhdsWithin_le_nhds
    exact ((h1.filter_mono nhdsWithin_le_nhds).and h2).exists
  obtain ⟨x, h, h', σ, σ', hfr, hk, hk', hσ, hσ', hgr⟩ := D.pencil_core
    (m := Option (Fin M)) (ι := Fin (bEs T)) (fun o => o.elim p P) (fun o => o.elim q Q)
    (fun o => o.elim c coef) g g' hg hg' (fun o => o.elim r ρ) (fun o => o.elim r' ρ')
    (by rintro (_ | a) i <;> [exact hr i; exact hρ a i])
    (by rintro (_ | a) i <;> [exact hr' i; exact hρ' a i])
    (by
      have e : (Matrix.of fun i j => ∑ o : Option (Fin M), (o.elim c coef : ℂ) *
          τ y ((o.elim r ρ : Fin (bEs T) → Idx m₁ m₂ m₃ → ℂ) i)
            ((o.elim r' ρ' : Fin (bEs T) → Idx m₁ m₂ m₃ → ℂ) j)) = G₀ + c • G₁ := by
        ext i j
        simp only [Matrix.of_apply, Fintype.sum_option, Option.elim_none, Option.elim_some, G₀, G₁,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [e]; exact hc1)
    a₀ (by
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some]
      rw [add_comm]; exact hc2)
  -- maximal rank at `x`
  have hx : (T.Lt t x).rank = twoR T := by
    have h1 := finrank_ker_add_rank T t x
    have h2 := finrank_ker_add_rank T t y
    have h3 := rank_Lt_le_twoR T t x
    have h4 : finrank ℂ (LinearMap.ker (tri (T.tauExp t) x)) + 2 =
      finrank ℂ (LinearMap.ker (tri (T.tauExp t) y)) := hfr
    omega
  have hle := gram_le_bDs_exp' T t hx (fun o : Option (Fin M) => o.elim j l) (fun o => o.elim p P)
    (fun o => o.elim q Q) (by rintro (_ | a) <;> [exact hp; exact hP a])
    (by rintro (_ | a) <;> [exact hq; exact hQ a]) (fun o => o.elim c coef) h h' hk hk' σ σ' hσ hσ' hgr
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hle
  omega

end S3Q
