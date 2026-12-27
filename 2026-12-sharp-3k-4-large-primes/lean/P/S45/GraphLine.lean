import P.S45.OrbLinesTransport
import P.S45.Iso3Lines

/-!
# S45/GraphLine — `Iso3.GraphLineGen` at chart points with the facts of B3.5

Source: `w2-a6.tex` l.1008–1014.

At a chart point `(t, v)` with `PtFacts G T t v ρ` and `GoodPt G T t v w`, with `x = y + w`, `X = Z_t x`, and a form
`lam` with `lam(Z_t (h₀ + β w)) = β` on `H_x = H₀ ⊕ ℂ w`:

* `Zt_mem_ptJointSp`: `Z_t K ⊆ PtJointSp` (for `k ∈ K`, `τ(h₀ + β w, k, ·) = β τ(x, k, ·)`);
* `genK_w_K`: every member of the chain of `g = Z_t w` at the value `1` lies in `Z_t K` (the relation
  `τ(x, u₁, ·) = τ(w, u, ·) − τ(x, u, ·) = −τ(y, u, ·)` with `u₁ ∈ K` forces `ν u₁ ∈ ℂ ν w`, so `u₁ ∈ H_x` and
  `u ∈ K`);
* `mem_ptJointSp_iff`: `PtJointSp = Z_t K`;
* `graphLine_at`: the line clause, with `e = Z_t e₀`, `e₀ ∈ K`, `ν e₀ = δ_i`;
* `graphLineGen_of`: `GraphLineGen ED sℓ G` (with `cZ = 1`) when `PtFacts` holds at the points with `GoodPt`.

No operator on `D/K` enters: only `ρ ≠ 0`, `ν(K) = ℂ³`, the determinant formula on `D × K × K` and `y ∈ H₀`
of `PtFacts` are used.
-/

open Module MvPolynomial Matrix

noncomputable section

namespace Circle.S45.Iso3

variable {m₁ m₂ m₃ : ℕ}

section Pt

variable {G : FocalChart m₁ m₂ m₃} {T : Trio m₁ m₂ m₃} {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ} {ρ : ℂ}

/-- `τ(y + w, k, q) = ρ det(ν q, ν w, ν k)` for `w, k ∈ K` -/
theorem tri_x_K (PF : PtFacts G T t v ρ) {w k : Idx m₁ m₂ m₃ → ℂ} (hw : w ∈ G.Kker T t v)
    (hk : k ∈ G.Kker T t v) (q : Idx m₁ m₂ m₃ → ℂ) :
    tri (T.tauExp t) (G.y t v + w) k q = ρ * S3.det3 (G.nu t v q) (G.nu t v w) (G.nu t v k) := by
  simp only [map_add, LinearMap.add_apply]
  rw [PF.tri_KK PF.yK hk, PF.nu_y, det3_zero2, mul_zero, zero_add, PF.tri_KK hw hk]

/-- `τ(y, p, k) = 0` for `k ∈ K` -/
theorem tri_y_K {k : Idx m₁ m₂ m₃ → ℂ} (hk : k ∈ G.Kker T t v) (p : Idx m₁ m₂ m₃ → ℂ) :
    tri (T.tauExp t) (G.y t v) p k = 0 := by
  rw [(S3.alt3_tauExp T t).h23, (S3.mem_Kker_iff G T t v k).1 hk]
  simp

/-- a vector `n` of `ℂ³` with `det(n, ν w, ν k) = 0` for all `k ∈ K` is a multiple of `ν w` -/
theorem smul_of_det_K (PF : PtFacts G T t v ρ) {w : Idx m₁ m₂ m₃ → ℂ} (hgood : GoodPt G T t v w)
    {n : Fin 3 → ℂ}
    (h : ∀ k ∈ G.Kker T t v, S3.det3 n (G.nu t v w) (G.nu t v k) = 0) : ∃ β : ℂ, n = β • G.nu t v w := by
  have hνw : G.nu t v w ≠ 0 := fun h0 => hgood.2.2.1 0 (by rw [h0]; rfl)
  refine exists_smul_of_det3 hνw fun c => ?_
  obtain ⟨k, hk, rfl⟩ := PF.onto c
  have := h k hk
  simp only [S3.det3] at this ⊢
  linear_combination -this

/-- `a ∈ K` with `ν a ∈ ℂ ν w` lies in `ker L_t(y + w)` -/
theorem ker_of_nu {w : Idx m₁ m₂ m₃ → ℂ} (hgood : GoodPt G T t v w) {a : Idx m₁ m₂ m₃ → ℂ}
    (ha : a ∈ G.Kker T t v) {β : ℂ} (hν : G.nu t v a = β • G.nu t v w) :
    tri (T.tauExp t) (G.y t v + w) a = 0 := by
  have hK : a - β • w ∈ G.Kker T t v :=
    (Ksub G T t v).sub_mem ha ((Ksub G T t v).smul_mem β hgood.2.1)
  have hT : a - β • w ∈ G.Ttan t v := by
    show G.nu t v (a - β • w) = 0
    rw [← nuL_apply G t v (a - β • w), map_sub, map_smul, nuL_apply, nuL_apply, hν, sub_self]
  exact (kerx_iff hgood a).2 ⟨a - β • w, ⟨hK, hT⟩, β, (sub_add_cancel a (β • w)).symm⟩

/-- `Z_t w ∈ H_X` -/
theorem Zt_w_ker {w : Idx m₁ m₂ m₃ → ℂ} (hgood : GoodPt G T t v w) :
    S3.G16.Zt T t w ∈ LinearMap.ker (tri (T.tauZ (Complex.exp t)) (S3.G16.Zt T t (G.y t v + w))) := by
  rw [kerZ_iff, Zi_Zt]
  exact (kerx_iff hgood _).2 ⟨0, zero_H0, 1, by simp⟩

/-- **`Z_t K` lies in the joint space of the graph form** -/
theorem Zt_mem_ptJointSp (PF : PtFacts G T t v ρ) {w : Idx m₁ m₂ m₃ → ℂ} (hgood : GoodPt G T t v w)
    {lam : Idx m₁ m₂ m₃ → ℂ}
    (hlam : ∀ h₀ ∈ G.H0 T t v, ∀ β : ℂ, ∑ a, lam a * S3.G16.Zt T t (h₀ + β • w) a = β)
    {k : Idx m₁ m₂ m₃ → ℂ} (hk : k ∈ G.Kker T t v) :
    S3.G16.Zt T t k ∈ PtJointSp T (Complex.exp t) (S3.G16.Zt T t (G.y t v + w)) lam := by
  unfold PtJointSp
  rw [Submodule.mem_iInf]
  rintro ⟨g', hg'⟩
  obtain ⟨h₀, hh, β, hg⟩ := (kerx_iff hgood _).1 ((kerZ_iff T t _ g').1 hg')
  have hg'' : g' = S3.G16.Zt T t (h₀ + β • w) := by rw [← hg, Zt_Zi]
  subst hg''
  refine Submodule.mem_iSup_of_mem 1 ?_
  show S3.G16.Zt T t k ∈ genK T (Complex.exp t) (S3.G16.Zt T t (G.y t v + w))
    (S3.G16.Zt T t (h₀ + β • w)) (∑ a, lam a * S3.G16.Zt T t (h₀ + β • w) a) 1
  rw [hlam h₀ hh β]
  refine mem_genK_succ.2 ⟨0, Submodule.zero_mem _, fun q => ?_⟩
  have e := PF.eigen_K (w := w) hh hk β (Zi T t q)
  rw [triZ T t (h₀ + β • w), triZ T t (G.y t v + w), Zt_Zi] at e
  rw [e]
  simp

/-- **the chain of `Z_t w` at the value `1` lies in `Z_t K`** -/
theorem genK_w_K (PF : PtFacts G T t v ρ) {w : Idx m₁ m₂ m₃ → ℂ} (hgood : GoodPt G T t v w) :
    ∀ (n : ℕ) (u : Idx m₁ m₂ m₃ → ℂ),
      u ∈ genK T (Complex.exp t) (S3.G16.Zt T t (G.y t v + w)) (S3.G16.Zt T t w) 1 n →
      Zi T t u ∈ G.Kker T t v := by
  have hw := hgood.2.1
  intro n
  induction n with
  | zero =>
    intro u hu
    have hu' : u ∈ LinearMap.ker (tri (T.tauZ (Complex.exp t)) (S3.G16.Zt T t (G.y t v + w))) := hu
    obtain ⟨h', hh', c', hc'⟩ := (kerx_iff hgood _).1 ((kerZ_iff T t _ u).1 hu')
    rw [hc']
    exact (Ksub G T t v).add_mem hh'.1 ((Ksub G T t v).smul_mem c' hw)
  | succ n ih =>
    intro u hu
    obtain ⟨u₁, hu₁, hid⟩ := mem_genK_succ.1 hu
    have ha₁ : Zi T t u₁ ∈ G.Kker T t v := ih u₁ hu₁
    have key : ∀ q, tri (T.tauExp t) (G.y t v + w) (Zi T t u₁) q =
        tri (T.tauExp t) w (Zi T t u) q - 1 * tri (T.tauExp t) (G.y t v + w) (Zi T t u) q := fun q => by
      have := hid (S3.G16.Zt T t q)
      rw [triZ, triZ, triZ, Zt_Zi, Zt_Zi]
      exact this
    obtain ⟨β, hβ⟩ : ∃ β : ℂ, G.nu t v (Zi T t u₁) = β • G.nu t v w := by
      refine smul_of_det_K PF hgood fun k hk => ?_
      have h := key k
      rw [tri_x_K PF hw ha₁ k] at h
      have e0 := tri_y_K (T := T) hk (Zi T t u)
      simp only [map_add, LinearMap.add_apply, one_mul] at h
      have hd : ρ * S3.det3 (G.nu t v k) (G.nu t v w) (G.nu t v (Zi T t u₁)) = 0 := by
        linear_combination h - e0
      have d := (mul_eq_zero.1 hd).resolve_left PF.hρ
      simp only [S3.det3] at d ⊢
      linear_combination -d
    have hx1 := ker_of_nu hgood ha₁ hβ
    refine (S3.mem_Kker_iff G T t v _).2 (LinearMap.ext fun q => ?_)
    have h := key q
    rw [hx1] at h
    simp only [map_add, LinearMap.add_apply, LinearMap.zero_apply, one_mul] at h
    rw [LinearMap.zero_apply]
    linear_combination h

/-- the joint space of the graph form lies in `Z_t K` -/
theorem ptJointSp_K (PF : PtFacts G T t v ρ) {w : Idx m₁ m₂ m₃ → ℂ} (hgood : GoodPt G T t v w)
    {lam : Idx m₁ m₂ m₃ → ℂ}
    (hlam : ∀ h₀ ∈ G.H0 T t v, ∀ β : ℂ, ∑ a, lam a * S3.G16.Zt T t (h₀ + β • w) a = β)
    {u : Idx m₁ m₂ m₃ → ℂ}
    (hu : u ∈ PtJointSp T (Complex.exp t) (S3.G16.Zt T t (G.y t v + w)) lam) :
    Zi T t u ∈ G.Kker T t v := by
  have h1 : ∑ a, lam a * S3.G16.Zt T t w a = 1 := by simpa using hlam 0 zero_H0 1
  have h2 : u ∈ ⨆ n, genK T (Complex.exp t) (S3.G16.Zt T t (G.y t v + w)) (S3.G16.Zt T t w)
      (∑ a, lam a * S3.G16.Zt T t w a) n := (Submodule.mem_iInf _).1 hu ⟨_, Zt_w_ker hgood⟩
  rw [h1] at h2
  have hle : (⨆ n, genK T (Complex.exp t) (S3.G16.Zt T t (G.y t v + w)) (S3.G16.Zt T t w) 1 n) ≤
      (Ksub G T t v).comap (Zi T t) :=
    iSup_le fun n u hu => genK_w_K PF hgood n u hu
  exact hle h2

/-- **the joint space of the graph form is `Z_t K`** (`w2-a6.tex` l.1008–1010) -/
theorem mem_ptJointSp_iff (PF : PtFacts G T t v ρ) {w : Idx m₁ m₂ m₃ → ℂ} (hgood : GoodPt G T t v w)
    {lam : Idx m₁ m₂ m₃ → ℂ}
    (hlam : ∀ h₀ ∈ G.H0 T t v, ∀ β : ℂ, ∑ a, lam a * S3.G16.Zt T t (h₀ + β • w) a = β)
    (u : Idx m₁ m₂ m₃ → ℂ) :
    u ∈ PtJointSp T (Complex.exp t) (S3.G16.Zt T t (G.y t v + w)) lam ↔ Zi T t u ∈ G.Kker T t v :=
  ⟨fun hu => ptJointSp_K PF hgood hlam hu, fun hk => by
    have := Zt_mem_ptJointSp PF hgood hlam hk
    rwa [Zt_Zi] at this⟩

/-- **the line for the graph form at one chart point** (`w2-a6.tex` l.1008–1014) -/
theorem graphLine_at (PF : PtFacts G T t v ρ) {w : Idx m₁ m₂ m₃ → ℂ} (hgood : GoodPt G T t v w)
    {lam : Idx m₁ m₂ m₃ → ℂ}
    (hlam : ∀ h₀ ∈ G.H0 T t v, ∀ β : ℂ, ∑ a, lam a * S3.G16.Zt T t (h₀ + β • w) a = β) (i : Fin 3) :
    ∃ e : Idx m₁ m₂ m₃ → ℂ,
      ∀ q ∈ (onList i : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)),
      ∀ u ∈ PtJointSp T (Complex.exp t) (S3.G16.Zt T t (G.y t v + w)) lam,
        (∀ u' ∈ PtJointSp T (Complex.exp t) (S3.G16.Zt T t (G.y t v + w)) lam,
          tri (T.tauZ (Complex.exp t)) (S3.G16.Zt T t (G.y t v + w)) (q - u) u' = 0) →
        ∃ c : ℂ, u - c • e ∈ LinearMap.ker (tri (T.tauZ (Complex.exp t)) (S3.G16.Zt T t (G.y t v + w))) := by
  have hw := hgood.2.1
  obtain ⟨e₀, he₀K, he₀⟩ := PF.onto (Pi.single i 1)
  refine ⟨S3.G16.Zt T t e₀, fun q hq u hu horth => ?_⟩
  have hk₀ : Zi T t u ∈ G.Kker T t v := ptJointSp_K PF hgood hlam hu
  have hq' : Zi T t q ∈ (onList i : Submodule ℂ (Idx m₁ m₂ m₃ → ℂ)) := fun a ha => by
    show Complex.exp (-(t * (T.startOf a : ℂ))) * q a = 0
    rw [hq a ha, mul_zero]
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, G.nu t v (Zi T t q - Zi T t u) = β • G.nu t v w := by
    refine smul_of_det_K PF hgood fun k hk => ?_
    have h0 : tri (T.tauExp t) (G.y t v + w) (Zi T t q - Zi T t u) k = 0 := by
      have := horth (S3.G16.Zt T t k) (Zt_mem_ptJointSp PF hgood hlam hk)
      rw [triZ, Zt_sub, Zt_Zi, Zt_Zi]
      exact this
    rw [(S3.alt3_tauExp T t).h23, tri_x_K PF hw hk, neg_eq_zero] at h0
    exact (mul_eq_zero.1 h0).resolve_left PF.hρ
  rw [← nuL_apply G t v (Zi T t q - Zi T t u), map_sub, nuL_apply, nuL_apply] at hβ
  have hq1 : G.nu t v (Zi T t q) = G.nu t v (Zi T t q) i • (Pi.single i 1 : Fin 3 → ℂ) := by
    funext l
    by_cases hl : i = l
    · subst hl; simp
    · rw [nu_of_mem G t v hl hq']; simp [Ne.symm hl]
  have hK : Zi T t u - G.nu t v (Zi T t q) i • e₀ ∈ G.Kker T t v :=
    (Ksub G T t v).sub_mem hk₀ ((Ksub G T t v).smul_mem _ he₀K)
  have hν : G.nu t v (Zi T t u - G.nu t v (Zi T t q) i • e₀) = (-β) • G.nu t v w := by
    rw [← nuL_apply G t v (Zi T t u - G.nu t v (Zi T t q) i • e₀), map_sub, map_smul, nuL_apply, nuL_apply,
      he₀, ← hq1, neg_smul, ← hβ]
    abel
  have hker := ker_of_nu hgood hK hν
  refine ⟨G.nu t v (Zi T t q) i, (kerZ_iff T t _ _).2 ?_⟩
  rw [map_sub, map_smul, Zi_Zt]
  exact hker

end Pt

/-- **`GraphLineGen` from the facts of B3.5 at the chart points** (`cZ = 1`): the hypothesis is `PtFacts` at
every `(t, v)` carrying a decomposition with `GoodPt`. -/
theorem graphLineGen_of {T : Trio m₁ m₂ m₃} (ED : EigenData T) (sℓ : Fin ED.n) (G : FocalChart m₁ m₂ m₃)
    (hPF : ∀ (t : ℂ) (v w : Idx m₁ m₂ m₃ → ℂ), GoodPt G T t v w → ∃ ρ : ℂ, PtFacts G T t v ρ) :
    GraphLineGen ED sℓ G := by
  refine ⟨1, one_ne_zero, fun t v w hgood _ Lam _ s₀ _ hlam i => ?_⟩
  obtain ⟨ρ, PF⟩ := hPF t v w hgood
  exact graphLine_at PF hgood hlam i

/-- the same with `PtFacts` at every chart point -/
theorem graphLineGen_of_pt {T : Trio m₁ m₂ m₃} (ED : EigenData T) (sℓ : Fin ED.n) (G : FocalChart m₁ m₂ m₃)
    (hPF : ∀ (t : ℂ) (v : Idx m₁ m₂ m₃ → ℂ), G.Pt t v → ∃ ρ : ℂ, PtFacts G T t v ρ) :
    GraphLineGen ED sℓ G :=
  graphLineGen_of ED sℓ G fun t v _ hgood => hPF t v hgood.1

end Circle.S45.Iso3

#print axioms Circle.S45.Iso3.graphLineGen_of
#print axioms Circle.S45.Iso3.mem_ptJointSp_iff
