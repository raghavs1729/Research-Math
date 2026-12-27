import P.S45.IsoLines
import P.S45.TriConst

/-!
# S45/IsoActive — "every eigenform from `U` is active" from the constituents (block (II) of `IsoU`)

`prop:w2-tri`, part (iii), paragraph "Every eigenform from `U` is active" (`w2-a7.tex` l.238–245), in algebraic form.
At one `a` with `a₁a₂a₃ ≠ 0`, `TriData.ActiveAt D a` is the interface the chart has to supply:

* the joint spaces of the commuting family `{A_a} ∪ Z` as spectral projections `π_λ` (sum `1`, pairwise
  `ω`-orthogonal, commuting with `A_a` and `Z`, preserving every stable subspace, generalized eigenvalues
  `(μ_λ, ψ_λ)`);
* a predicate `Act` ("`λ ∈ Δ`") with: on an active space `A_a` is a scalar and every list projects into a line
  (`prop:w2-orbit`, `d_λ = 1`, `prop:w2-planes` (a));
* `two`: two inactive forms with the same `ψ` have the same `μ` (otherwise, by `eq:w2-lamform`,
  `(1+μ)λ - (1+μ')λ' = (μ-μ')ℓ` would vanish on `𝒰`, against `ℓ ∈ Δ`);
* `loop`: activity is constant on the forms occurring in one constituent of `U` (the continuation along the loop
  in `a₁` permutes them cyclically and preserves `Δ`).

`TriData.linesAt_of_active`: `ActiveAt D a` and `a₁a₂a₃ ≠ 0` give `LinesAt D a`. The proof uses the constituents of
`U` (`TriData.constituent_U`, `TriData.exists_chain`): on a constituent `A_a = χ(a) + N` with `N³ = ±c a₁a₂a₃ ≠ 0`
and `N` not a scalar, so a constituent carries two forms with distinct `μ` and the same `ψ`.
`TriData.isoU_of_active`: `ActiveAt` on a nonempty open set of `a` with `a₁a₂a₃ ≠ 0` gives `D.IsoU`.
-/

open Module

noncomputable section

namespace Circle

namespace S45

namespace Iso

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem pow_mem {T : End ℂ V} {P : Submodule ℂ V} (hT : ∀ x ∈ P, T x ∈ P) (k : ℕ) {x : V} (hx : x ∈ P) :
    (T ^ k) x ∈ P := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hT _ ih

theorem shift_mem {T : End ℂ V} {P : Submodule ℂ V} (hT : ∀ x ∈ P, T x ∈ P) (c : ℂ) :
    ∀ x ∈ P, (T - c • (1 : End ℂ V)) x ∈ P := fun x hx => by
  rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
  exact P.sub_mem (hT x hx) (P.smul_mem c hx)

/-- an eigenvector modulo `P` for `d` is one for `(d - c)^k` under `(T - c)^k` -/
theorem cong_pow {T : End ℂ V} {P : Submodule ℂ V} (hT : ∀ x ∈ P, T x ∈ P) {y : V} {d : ℂ}
    (h : T y - d • y ∈ P) (c : ℂ) (k : ℕ) :
    ((T - c • (1 : End ℂ V)) ^ k) y - (d - c) ^ k • y ∈ P := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (T - c • (1 : End ℂ V)) (((T - c • (1 : End ℂ V)) ^ k) y - (d - c) ^ k • y) ∈ P :=
      shift_mem hT c _ ih
    have h2 : (d - c) ^ k • (T y - d • y) ∈ P := P.smul_mem _ h
    have e : ((T - c • (1 : End ℂ V)) ^ (k + 1)) y - (d - c) ^ (k + 1) • y =
        (T - c • (1 : End ℂ V)) (((T - c • (1 : End ℂ V)) ^ k) y - (d - c) ^ k • y) +
          (d - c) ^ k • (T y - d • y) := by
      rw [pow_succ', mul_apply_eq_comp]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, pow_succ]
      module
    rw [e]; exact P.add_mem h1 h2

/-- a vector outside `P` that is an eigenvector modulo `P` for `d` and a generalized eigenvector for `c` -/
theorem eq_of_gen {T : End ℂ V} {P : Submodule ℂ V} (hT : ∀ x ∈ P, T x ∈ P) {y : V} {d c : ℂ}
    (hy : y ∉ P) (h : T y - d • y ∈ P) {k : ℕ} (hk : ((T - c • (1 : End ℂ V)) ^ k) y = 0) : c = d := by
  by_contra hne
  have h1 := cong_pow hT h c k
  rw [hk, zero_sub, neg_mem_iff] at h1
  have h0 : (d - c) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 (Ne.symm hne))
  exact hy ((P.smul_mem_iff h0).1 h1)

/-- from a generalized eigenvector outside `P` to an eigenvector modulo `P` -/
theorem descend {T : End ℂ V} {P Q : Submodule ℂ V} (hQ : ∀ x ∈ Q, T x ∈ Q) {x : V}
    (hxQ : x ∈ Q) (hxP : x ∉ P) {c : ℂ} {k : ℕ} (hk : ((T - c • (1 : End ℂ V)) ^ k) x = 0) :
    ∃ j : ℕ, ((T - c • (1 : End ℂ V)) ^ j) x ∈ Q ∧ ((T - c • (1 : End ℂ V)) ^ j) x ∉ P ∧
      T (((T - c • (1 : End ℂ V)) ^ j) x) - c • ((T - c • (1 : End ℂ V)) ^ j) x ∈ P := by
  classical
  have hex : ∃ j, ((T - c • (1 : End ℂ V)) ^ j) x ∈ P := ⟨k, by rw [hk]; exact P.zero_mem⟩
  have hmin := @Nat.find_min _ _ hex
  have hspec := Nat.find_spec hex
  rcases hj : Nat.find hex with _ | j
  · rw [hj] at hspec; exact absurd (by simpa using hspec) hxP
  · refine ⟨j, pow_mem (shift_mem hQ c) j hxQ, hmin (by rw [hj]; exact Nat.lt_succ_self j), ?_⟩
    rw [hj, pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply] at hspec
    exact hspec

end Iso

namespace TriData

open Iso

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (D : TriData V)

/-- `A_a = Σ a_m A_m` -/
abbrev Aa (a : Fin 3 → ℂ) : End ℂ V := ∑ m, a m • D.A m

/-- the pair `(μ, ψ)` occurs in `Q/P`: a joint eigenvector modulo `P` of `A_a` and `Z` in `Q` outside `P` -/
def Occurs (a : Fin 3 → ℂ) (P Q : Submodule ℂ V) (μ : ℂ) (ψ : End ℂ V → ℂ) : Prop :=
  ∃ v ∈ Q, v ∉ P ∧ D.Aa a v - μ • v ∈ P ∧ ∀ z ∈ D.Z, z v - ψ z • v ∈ P

/-- **the activity interface at `a`** (what the chart supplies at `x = y + Σ a_m v_m*`; see the file header) -/
def ActiveAt (a : Fin 3 → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (π : ι → End ℂ V) (μ : ι → ℂ) (ψ : ι → End ℂ V → ℂ) (Act : ι → Prop),
    (∀ u, ∑ l, π l u = u) ∧
    (∀ l l', l ≠ l' → ∀ u w, D.ω (π l u) (π l' w) = 0) ∧
    (∀ l, ∀ R, Tri.Stab D.A D.Z R → ∀ u ∈ R, π l u ∈ R) ∧
    (∀ l u, π l (D.Aa a u) = D.Aa a (π l u)) ∧
    (∀ l u, ∃ k : ℕ, ((D.Aa a - μ l • (1 : End ℂ V)) ^ k) (π l u) = 0) ∧
    (∀ l, ∀ z ∈ D.Z, ∀ u, ∃ k : ℕ, ((z - ψ l z • (1 : End ℂ V)) ^ k) (π l u) = 0) ∧
    (∀ l, Act l → (∀ u, D.Aa a (π l u) = μ l • π l u) ∧
      ∀ i, ∃ e : V, ∀ p ∈ D.L i, ∃ c : ℂ, π l p = c • e) ∧
    (∀ l l', ¬Act l → ¬Act l' → (∀ z ∈ D.Z, ψ l z = ψ l' z) → μ l = μ l') ∧
    (∀ P Q, D.Constituent P Q → Q ≤ D.U → ∀ l l',
      D.Occurs a P Q (μ l) (ψ l) → D.Occurs a P Q (μ l') (ψ l') → Act l → Act l')

theorem Aa_mem {R : Submodule ℂ V} (hR : Tri.Stab D.A D.Z R) (a : Fin 3 → ℂ) : ∀ x ∈ R, D.Aa a x ∈ R :=
  fun x hx => by
    rw [LinearMap.sum_apply]
    exact R.sum_mem fun m _ => by
      rw [LinearMap.smul_apply]; exact R.smul_mem _ (hR.1 m x hx)

theorem stdE_diag (c : ℂ) (a : Fin 3 → ℂ) : ∑ m, a m * Tri.stdE c m 0 0 = 0 := by
  simp [Tri.stdE, Fin.sum_univ_three]

theorem dualE_diag (c : ℂ) (a : Fin 3 → ℂ) : ∑ m, a m * Tri.dualE c m 0 0 = 0 := by
  simp [Tri.dualE, Tri.stdE, Fin.sum_univ_three]

/-- **every form meeting `U` is active** (`prop:w2-tri` (iii), from the constituents): the planes and lines at
`a` from the activity interface -/
theorem linesAt_of_active {a : Fin 3 → ℂ} (ha : a 0 * a 1 * a 2 ≠ 0) (h : D.ActiveAt a) : D.LinesAt a := by
  classical
  obtain ⟨ι, _, π, μ, ψ, Act, hsum, horth, hst, hcomA, hgenA, hgenZ, hplane, htwo, hloop⟩ := h
  refine ⟨ι, inferInstance, π, μ, hsum, horth, fun l => hst l _ D.stab_U, fun l => hst l _ D.stab_V0,
    fun l ⟨u, hu, h0⟩ => hplane l ?_⟩
  by_contra hAct
  set x := π l u with hx
  have hxU : x ∈ D.U := hst l _ D.stab_U u hu
  -- the constituent of `U` in which `x` appears
  obtain ⟨n, F, hF0, hFn, hF⟩ := D.exists_chain D.stab_U
  have hmono : ∀ d j, j + d = n → F j ≤ D.U := by
    intro d
    induction d with
    | zero => intro j hj; rw [← hFn, ← hj]; exact le_rfl
    | succ d ih =>
      intro j hj
      exact (hF j (by omega)).lt.le.trans (ih (j + 1) (by omega))
  have hex : ∃ k, x ∈ F k := ⟨n, by rw [hFn]; exact hxU⟩
  have hkmin := @Nat.find_min _ _ hex
  have hkspec := Nat.find_spec hex
  rcases hk : Nat.find hex with _ | k
  · rw [hk, hF0] at hkspec; exact h0 ((Submodule.mem_bot ℂ).1 hkspec)
  have hkn : k < n := by
    have := Nat.find_min' hex (show x ∈ F n by rw [hFn]; exact hxU)
    omega
  rw [hk] at hkspec
  have hxP : x ∉ F k := hkmin (by rw [hk]; exact Nat.lt_succ_self k)
  have hc := hF k hkn
  have hQU : F (k + 1) ≤ D.U := hmono (n - (k + 1)) (k + 1) (by omega)
  generalize F k = P at hxP hc
  generalize F (k + 1) = Q at hkspec hc hQU
  obtain ⟨χ, ψ', c, E, s, e, hc0, hE, heQ, -, hind, hAe, hZ, hcube⟩ := D.constituent_U hc hQU
  have hPA := D.Aa_mem hc.stP a
  have hQA := D.Aa_mem hc.stQ a
  -- `ψ` on a form appearing in `Q/P`
  have hψ : ∀ l', ∀ y ∈ Q, y ∉ P → (∃ u', y = π l' u') → ∀ z ∈ D.Z, ψ l' z = ψ' z := by
    rintro l' y hyQ hyP ⟨u', rfl⟩ z hz
    obtain ⟨kk, hkk⟩ := hgenZ l' z hz u'
    exact eq_of_gen (hc.stP.2 z hz) hyP (hZ z hz _ hyQ) hkk
  -- `l` occurs in `Q/P`
  obtain ⟨kA, hkA⟩ := hgenA l u
  obtain ⟨j, hvQ, hvP, hveig⟩ := descend (P := P) hQA hkspec hxP hkA
  set v := ((D.Aa a - μ l • (1 : End ℂ V)) ^ j) x with hv
  have hoccl : D.Occurs a P Q (μ l) (ψ l) :=
    ⟨v, hvQ, hvP, hveig, fun z hz => by rw [hψ l x hkspec hxP ⟨u, rfl⟩ z hz]; exact hZ z hz v hvQ⟩
  -- `κ₀ = μ - χ(a)` is a cube root of `± c a₁a₂a₃`
  set χa : ℂ := ∑ m, a m * χ m with hχa
  set κ : ℂ := μ l - χa with hκ
  have hκ3 : κ ^ 3 = s * (c * a 0 * a 1 * a 2) := by
    by_contra hne
    have h1 := cong_pow hPA hveig χa 3
    have h2 := hcube a v hvQ
    have h3 : (s * (c * a 0 * a 1 * a 2) - κ ^ 3) • v ∈ P := by
      have : (s * (c * a 0 * a 1 * a 2) - κ ^ 3) • v =
          (((D.Aa a - χa • (1 : End ℂ V)) ^ 3) v - κ ^ 3 • v) -
            (((D.Aa a - χa • (1 : End ℂ V)) ^ 3) v - (s * (c * a 0 * a 1 * a 2)) • v) := by module
      rw [this]; exact P.sub_mem h1 h2
    exact hvP ((P.smul_mem_iff (sub_ne_zero.2 (Ne.symm hne))).1 h3)
  have hs0 : s ≠ 0 := by rcases hE with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hκ0 : κ ≠ 0 := by
    intro h0'
    rw [h0', zero_pow (by norm_num)] at hκ3
    have : c * (a 0 * a 1 * a 2) ≠ 0 := mul_ne_zero hc0 ha
    exact mul_ne_zero hs0 this (by rw [hκ3]; ring)
  -- `d = A_a - μ`; `d² u ∈ P` implies `d u ∈ P` on `Q`
  set d : End ℂ V := D.Aa a - μ l • (1 : End ℂ V) with hd
  have hPd := shift_mem hPA (μ l)
  have hQd := shift_mem hQA (μ l)
  have hN : D.Aa a - χa • (1 : End ℂ V) = d + κ • (1 : End ℂ V) := by
    rw [hd, hκ, sub_smul]; abel
  have hexp : (d + κ • (1 : End ℂ V)) ^ 3 = d * (d * d) + (3 * κ) • (d * d) + (3 * κ ^ 2) • d +
      κ ^ 3 • (1 : End ℂ V) := by
    simp only [pow_succ, pow_zero, one_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one,
      smul_add, smul_smul]
    module
  have hsq : ∀ w ∈ Q, d (d w) ∈ P → d w ∈ P := by
    intro w hw hdd
    have h2 := hcube a w hw
    rw [hN, hexp, ← hκ3] at h2
    have h3 : (3 * κ ^ 2) • d w ∈ P := by
      have : (3 * κ ^ 2) • d w = ((d * (d * d) + (3 * κ) • (d * d) + (3 * κ ^ 2) • d +
          κ ^ 3 • (1 : End ℂ V)) w - κ ^ 3 • w) - (d (d (d w)) + (3 * κ) • d (d w)) := by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, Module.End.one_apply]
        module
      rw [this]
      exact P.sub_mem h2 (P.add_mem (hPd _ hdd) (P.smul_mem _ hdd))
    exact (P.smul_mem_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hκ0))).1 h3
  have hnil : ∀ (m : ℕ), ∀ w ∈ Q, (d ^ (m + 1)) w ∈ P → d w ∈ P := by
    intro m
    induction m with
    | zero => intro w _ hw; simpa using hw
    | succ m ih =>
      intro w hw hm
      refine ih w hw ?_
      have hq : (d ^ m) w ∈ Q := pow_mem hQd m hw
      have : d (d ((d ^ m) w)) ∈ P := by
        have e : d (d ((d ^ m) w)) = (d ^ (m + 1 + 1)) w := by
          rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        rw [e]; exact hm
      have := hsq _ hq this
      rwa [pow_succ', mul_apply_eq_comp]
  -- `A_a` is not the scalar `μ` on `Q/P`: `d e₀ ∉ P`
  have hde : d (e 0) ∉ P := by
    intro hmem
    have hA0 : D.Aa a (e 0) - (χa • e 0 + ∑ r, (∑ m, a m * E m r 0) • e r) ∈ P := by
      have : D.Aa a (e 0) - (χa • e 0 + ∑ r, (∑ m, a m * E m r 0) • e r) =
          ∑ m, a m • (D.A m (e 0) - (χ m • e 0 + ∑ r, E m r 0 • e r)) := by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_sub, smul_add, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, hχa, Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm (f := fun r m => (a m * E m r 0) • e r)]
      rw [this]
      exact P.sum_mem fun m _ => P.smul_mem _ (hAe m 0)
    have hg : ∑ r, ((∑ m, a m * E m r 0) - (if r = 0 then κ else 0)) • e r ∈ P := by
      have : ∑ r, ((∑ m, a m * E m r 0) - (if r = 0 then κ else 0)) • e r =
          d (e 0) - (D.Aa a (e 0) - (χa • e 0 + ∑ r, (∑ m, a m * E m r 0) • e r)) := by
        rw [hd, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
        simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
          Finset.mem_univ, if_true, hκ]
        module
      rw [this]; exact P.sub_mem hmem hA0
    have h00 := congrFun (hind _ hg) 0
    have hdiag : ∑ m, a m * E m 0 0 = 0 := by
      rcases hE with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact stdE_diag c a
      · exact dualE_diag c a
    simp only [if_true, hdiag, zero_sub, Pi.zero_apply, neg_eq_zero] at h00
    exact hκ0 h00
  -- a second form in `Q/P`
  have hde' : ∃ l', π l' (d (e 0)) ∉ P := by
    by_contra hall
    push_neg at hall
    exact hde (by rw [← hsum (d (e 0))]; exact P.sum_mem fun l' _ => hall l')
  obtain ⟨l', hl'⟩ := hde'
  have hyQ : π l' (d (e 0)) ∈ Q := hst l' Q hc.stQ _ (hQd _ (heQ 0))
  obtain ⟨kA', hkA'⟩ := hgenA l' (d (e 0))
  obtain ⟨j', hvQ', hvP', hveig'⟩ := descend (P := P) hQA hyQ hl' hkA'
  have hoccl' : D.Occurs a P Q (μ l') (ψ l') :=
    ⟨_, hvQ', hvP', hveig', fun z hz => by
      rw [hψ l' _ hyQ hl' ⟨_, rfl⟩ z hz]; exact hZ z hz _ hvQ'⟩
  have hAct' : ¬Act l' := fun hA' => hAct (hloop P Q hc hQU l' l hoccl' hoccl hA')
  have hμ : μ l = μ l' := htwo l l' hAct hAct' fun z hz => by
    rw [hψ l x hkspec hxP ⟨u, rfl⟩ z hz, hψ l' _ hyQ hl' ⟨_, rfl⟩ z hz]
  -- contradiction: with `μ_{l'} = μ_l`, `π_{l'}(d e₀) = d (π_{l'} e₀)` is killed by a power of `d`
  have hcomd : π l' (d (e 0)) = d (π l' (e 0)) := by
    rw [hd, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, hcomA,
      LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
  have hwQ : π l' (e 0) ∈ Q := hst l' Q hc.stQ _ (heQ 0)
  rw [← hμ, ← hd, hcomd] at hkA'
  have hpow : (d ^ (kA' + 1)) (π l' (e 0)) ∈ P := by
    rw [pow_succ, mul_apply_eq_comp, hkA']; exact P.zero_mem
  exact hl' (by rw [hcomd]; exact hnil kA' _ hwQ hpow)

/-- **`eq:w2-isoU` from the activity interface on a nonempty open set of `a` with `a₁a₂a₃ ≠ 0`** -/
theorem isoU_of_active {Ω : Set (Fin 3 → ℂ)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (h0 : ∀ a ∈ Ω, a 0 * a 1 * a 2 ≠ 0) (h : ∀ a ∈ Ω, D.ActiveAt a) : D.IsoU :=
  D.isoU_of_lines hΩ hne fun a ha => D.linesAt_of_active (h0 a ha) (h a ha)

end TriData

end S45

end Circle
