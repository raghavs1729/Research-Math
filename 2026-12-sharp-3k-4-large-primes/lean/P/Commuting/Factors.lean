import P.Commuting.Trilinear

/-!
# B2.17 for a trilinear form (commuting.md l.46–83), as the source states it

`T` alternating trilinear on `D`, `x` of maximal rank `2d` of `T x`, `N = ker (T x)`.
* `exists_linear_factors`: distinct linear functionals `λ_s` on `N` with `λ_s(x) = 1` and multiplicities
  `d_s > 0`, `2 ∑ d_s = rank (T x)`, such that for all `h ∈ N` and any `2d` vectors `e` of `D`
  (in particular coordinate vectors) `pf (T h (eᵢ, eⱼ)) = pf (T x (eᵢ, eⱼ)) ∏ λ_s(h)^{d_s}` — identity (1);
  and `dim ker (T h) ≥ dim N + 2 · #{s : λ_s(h) = 0}`, with `ker (T h) = N` off the hyperplanes.
-/

open Module Module.End Matrix

namespace CommutingOps

variable {K : Type*} [Field K]

section kernel

variable {H E : Type*} [AddCommGroup H] [Module K H] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E] (A : H →ₗ[K] End K E) (hA : ∀ h k, Commute (A h) (A k))
  (ω : LinearMap.BilinForm K E) (hsa : ∀ h u v, ω (A h u) v = ω u (A h v))

include hA hsa in
/-- the kernel of `A h` on a joint space with `χ h = 0` has dimension at least two -/
theorem two_le_finrank_ker_inf [IsAlgClosed K] [CharZero K] (hω : ω.IsAlt)
    (hker : LinearMap.ker ω = ⊥) (χ : JointWeight A) {h : H} (h0 : χ.1 h = 0) :
    2 ≤ finrank K (LinearMap.ker (A h) ⊓ jointSpace A χ.1 : Submodule K E) := by
  set W := jointSpace A χ.1
  let B : LinearMap.BilinForm K W := (ω ∘ₗ A h).domRestrict₁₂ W W
  have hB : B.IsAlt := fun u => twisted_alt A ω hsa hω h _
  have hev := even_finrank_sub_finrank_ker B hB
  have hW := even_finrank_jointSpace A hA ω hsa hω hker χ.1
  -- the radical of `B` is the kernel of `A h` on `W`
  let R := (A h).restrict (mapsTo_jointSpace A hA χ.1 h)
  have hrad : LinearMap.ker B = LinearMap.ker R := by
    ext u
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro hu
      have h1 : A h u = 0 := by
        have h2 : A h (u : E) ∈ W ⊓ ω.orthogonal W := by
          refine ⟨mapsTo_jointSpace A hA χ.1 h u.2, fun v hv => ?_⟩
          have h3 : ω (A h u) v = 0 := LinearMap.congr_fun hu ⟨v, hv⟩
          exact hω.isRefl _ _ h3
        rwa [jointSpace_rad A hA ω hsa hω hker, Submodule.mem_bot] at h2
      exact Subtype.ext h1
    · intro hu
      have h1 : A h (u : E) = 0 := congrArg Subtype.val hu
      ext v
      show ω (A h u) v = 0
      rw [h1]; simp
  have hnil : IsNilpotent R := by
    have := isNilpotent_restrict A hA χ.1 h
    rwa [h0, zero_smul, sub_zero] at this
  have hpos : 0 < finrank K (LinearMap.ker R) := by
    rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    intro hbot
    obtain ⟨n, hn⟩ := hnil
    have hinj : Function.Injective (R ^ n) := by
      rw [Module.End.coe_pow]; exact (LinearMap.ker_eq_bot.1 hbot).iterate n
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot χ.2
    exact hv0 (congrArg Subtype.val (@hinj ⟨v, hv⟩ 0 (by rw [hn]; simp)))
  have hle : finrank K (LinearMap.ker R) ≤ finrank K W := Submodule.finrank_le _
  have heven : Even (finrank K (LinearMap.ker R)) := by
    rw [hrad] at hev
    exact (Nat.even_sub hle).1 hev |>.1 hW
  have hmap : (LinearMap.ker R).map W.subtype = LinearMap.ker (A h) ⊓ W := by
    ext v; constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨congrArg Subtype.val hu, u.2⟩
    · rintro ⟨hv, hvW⟩
      exact ⟨⟨v, hvW⟩, Subtype.ext hv, rfl⟩
  have heq : finrank K (LinearMap.ker (A h) ⊓ W : Submodule K E) = finrank K (LinearMap.ker R) := by
    rw [← hmap]; exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W.subtype W.injective_subtype _)).symm
  rw [heq]
  obtain ⟨m, hm⟩ := heven
  omega

include hA hsa in
/-- the growths add over the vanishing factors -/
theorem two_mul_card_le_finrank_ker [IsAlgClosed K] [CharZero K] (hω : ω.IsAlt)
    (hker : LinearMap.ker ω = ⊥) (h : H) (S : Finset (JointWeight A)) (hS : ∀ χ ∈ S, χ.1 h = 0) :
    2 * S.card ≤ finrank K (LinearMap.ker (A h)) := by
  classical
  let P : S → Submodule K E := fun χ => LinearMap.ker (A h) ⊓ jointSpace A χ.1.1
  have hind : iSupIndep P :=
    ((iSupIndep_jointSpace A hA).comp (f := fun χ : S => χ.1.1)
      (Subtype.val_injective.comp Subtype.val_injective)).mono fun χ => inf_le_right
  have h1 : ∑ χ : S, finrank K (P χ) ≤ finrank K (LinearMap.ker (A h)) := by
    have h2 : finrank K (⨆ χ, P χ : Submodule K E) = ∑ χ : S, finrank K (P χ) := by
      rw [Submodule.iSup_eq_range_dfinsupp_lsum,
        LinearMap.finrank_range_of_inj hind.dfinsupp_lsum_injective]
      exact Module.finrank_directSum (R := K) (fun χ : S => P χ)
    rw [← h2]
    exact Submodule.finrank_mono (iSup_le fun χ => inf_le_left)
  refine le_trans ?_ h1
  calc 2 * S.card = ∑ _χ : S, 2 := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun χ _ =>
      two_le_finrank_ker_inf A hA ω hsa hω hker χ.1 (hS χ.1 χ.2)

end kernel

section main

variable {D : Type*} [AddCommGroup D] [Module K D] [FiniteDimensional K D]

/-- **B2.17** for a trilinear form -/
theorem exists_linear_factors [IsAlgClosed K] [CharZero K] {T : D →ₗ[K] D →ₗ[K] D →ₗ[K] K}
    (hT : IsAlt3 T) {x : D}
    (hmax : ∀ y, finrank K (LinearMap.range (T y)) ≤ finrank K (LinearMap.range (T x))) :
    ∃ (m : ℕ) (lam : Fin m → Dual K (LinearMap.ker (T x))) (d : Fin m → ℕ),
      Function.Injective lam ∧ (∀ s, 0 < d s) ∧ (∀ s, lam s ⟨x, LinearMap.ext (hT.h12 x)⟩ = 1) ∧
      2 * ∑ s, d s = finrank K (LinearMap.range (T x)) ∧
      (∀ (h : LinearMap.ker (T x)) {n : ℕ} (_ : n = finrank K (LinearMap.range (T x))) (e : Fin n → D),
        pf (altGram (T h) e) = pf (altGram (T x) e) * ∏ s, lam s h ^ d s) ∧
      (∀ h : LinearMap.ker (T x), (∀ s, lam s h ≠ 0) → LinearMap.ker (T h) = LinearMap.ker (T x)) ∧
      ∀ (h : LinearMap.ker (T x)) (S : Finset (Fin m)), (∀ s ∈ S, lam s h = 0) →
        finrank K (LinearMap.ker (T x)) + 2 * S.card ≤ finrank K (LinearMap.ker (T h)) := by
  classical
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker (T x))
  set N := LinearMap.ker (T x)
  set A := op hT hC
  set ω := baseForm T x C
  have hA := op_commute hT hmax hC
  have hsa := op_selfAdj hT hC
  have hω : ω.IsAlt := fun u => hT.h23 x u
  have hker : LinearMap.ker ω = ⊥ := ker_baseForm hT hC
  have := finite_jointWeight A hA
  have := Fintype.ofFinite (JointWeight A)
  have hrk : finrank K C = finrank K (LinearMap.range (T x)) := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC
    have h2 := LinearMap.finrank_range_add_finrank_ker (T x)
    change _ + finrank K N = _ at h2
    omega
  have hev : ∀ χ : JointWeight A, 2 * (finrank K (jointSpace A χ.1) / 2) = finrank K (jointSpace A χ.1) :=
    fun χ => Nat.mul_div_cancel' (even_finrank_jointSpace A hA ω hsa hω hker χ.1).two_dvd
  have hx1 : A ⟨x, LinearMap.ext (hT.h12 x)⟩ = 1 := op_self hT hC
  let q := (Fintype.equivFin (JointWeight A)).symm
  -- `T h` only sees the `C`-components
  have hproj : ∀ v : D, ∃ c : C, v - c ∈ N := by
    intro v
    obtain ⟨n, hn, c, hc, rfl⟩ := Submodule.mem_sup.1 (hC.sup_eq_top ▸ Submodule.mem_top : v ∈ N ⊔ C)
    exact ⟨⟨c, hc⟩, by simpa using hn⟩
  have hTh : ∀ (h : N) (u n : D), n ∈ N → T h u n = 0 ∧ T h n u = 0 := by
    intro h u n hn
    have h1 := kills_kernel hT hmax u h.2 hn
    exact ⟨by rw [hT.swap23, h1, neg_zero], h1⟩
  have hred : ∀ (h : N) (u v : D) (c c' : C), u - c ∈ N → v - c' ∈ N → T h u v = ω (A h c) c' := by
    intro h u v c c' hu hv
    rw [op_spec hT hC]
    have h1 := (hTh h v _ hu).2
    have h2 := (hTh h c _ hv).1
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1
    rw [map_sub, sub_eq_zero] at h2
    rw [h1, h2]
  refine ⟨Fintype.card (JointWeight A), fun s => (q s).toDual A hA,
    fun s => finrank K (jointSpace A (q s).1) / 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (JointWeight.toDual_injective A hA).comp q.injective
  · intro s
    have h1 := hev (q s)
    have h2 : finrank K (jointSpace A (q s).1) ≠ 0 := fun e => (q s).2 (Submodule.finrank_eq_zero.1 e)
    show 0 < finrank K (jointSpace A (q s).1) / 2
    omega
  · intro s
    exact weight_eq_one A hx1 (q s)
  · rw [Finset.mul_sum, q.sum_comp (fun χ : JointWeight A => 2 * (finrank K (jointSpace A χ.1) / 2)),
      Finset.sum_congr rfl fun χ _ => hev χ, sum_finrank A hA, hrk]
  · intro h n hn e
    rw [← hrk] at hn
    subst hn
    choose c hc using fun i => hproj (e i)
    have hg : ∀ k : N, altGram (T k) e = altGram (ω ∘ₗ A k) c := by
      intro k; ext i j; exact hred k _ _ _ _ (hc i) (hc j)
    have hgx := hg ⟨x, LinearMap.ext (hT.h12 x)⟩
    rw [hg h, show altGram (T x) e = _ from hgx, pf_factor A hA ω hsa hω hker hx1 h c]
    congr 1
    exact (q.prod_comp fun χ : JointWeight A => χ.1 h ^ (finrank K (jointSpace A χ.1) / 2)).symm
  · intro h hh
    apply le_antisymm
    · intro v hv
      obtain ⟨c, hc⟩ := hproj v
      have hdet : LinearMap.det (A h) ≠ 0 := by
        rw [det_eq_prod A hA]
        refine Finset.prod_ne_zero_iff.2 fun χ _ => pow_ne_zero _ ?_
        have := hh (q.symm χ)
        simpa [JointWeight.toDual_apply] using this
      have h1 : A h c = 0 := by
        have : ω (A h c) = 0 := by
          ext c'
          rw [← hred h v c' c c' hc (by simp), LinearMap.mem_ker.1 hv]; simp
        rwa [← LinearMap.mem_ker, hker, Submodule.mem_bot] at this
      have h2 : c = 0 :=
        LinearMap.ker_eq_bot'.1 ((LinearMap.isUnit_iff_ker_eq_bot _).1
          ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))) c h1
      have h3 : v ∈ N := by simpa [h2] using hc
      exact h3
    · intro n hn
      exact LinearMap.ext fun u => (hTh h u n hn).2
  · intro h S hS
    have h1 := two_mul_card_le_finrank_ker A hA ω hsa hω hker h (S.map q.toEmbedding) (by
      intro χ hχ
      obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 hχ
      exact hS s hs)
    rw [Finset.card_map] at h1
    set R := (LinearMap.ker (A h)).map C.subtype
    have h2 : finrank K R = finrank K (LinearMap.ker (A h)) :=
      (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective C.subtype C.injective_subtype _)).symm
    have hdisj : N ⊓ R = ⊥ := by
      rw [eq_bot_iff]
      rintro v ⟨hv, c, -, rfl⟩
      exact (Submodule.disjoint_def.1 hC.disjoint) _ hv c.2
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq N R
    rw [hdisj, finrank_bot] at h3
    have h4 : N ⊔ R ≤ LinearMap.ker (T h) := by
      refine sup_le (fun n hn => LinearMap.ext fun u => (hTh h u n hn).2) ?_
      rintro _ ⟨c, hc, rfl⟩
      refine LinearMap.ext fun u => ?_
      obtain ⟨c', hc'⟩ := hproj u
      rw [hred h _ u c c' (by simp) hc', LinearMap.mem_ker.1 hc]; simp
    have h5 := Submodule.finrank_mono h4
    change finrank K N + _ ≤ _
    omega

end main

end CommutingOps

namespace CommutingOps

variable {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- commuting.md l.81–83: "when `d_s = 1` the nilpotent part on `E_s` is zero since every alternating form in
dimension two is proportional to a fixed nonzero one" — an `ω`-self-adjoint operator on a two-dimensional space
with nondegenerate alternating `ω` is a scalar -/
theorem selfAdj_eq_smul_of_finrank_two [CharZero K] (ω : LinearMap.BilinForm K E) (hω : ω.IsAlt)
    (hker : LinearMap.ker ω = ⊥) (h2 : finrank K E = 2) (B : Module.End K E)
    (hB : ∀ u v, ω (B u) v = ω u (B v)) : ∃ c : K, B = c • 1 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank K E)
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  obtain ⟨f, hf⟩ : ∃ f, ω e f ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    apply he
    have : e ∈ LinearMap.ker ω := LinearMap.mem_ker.2 (LinearMap.ext hc)
    rwa [hker, Submodule.mem_bot] at this
  have hswap := alt_swap hω
  have hli : LinearIndependent K ![e, f] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h1 := congrArg (ω e) hab
    have h3 := congrArg (fun v => ω v f) hab
    simp only [map_add, map_smul, hω e, smul_eq_mul, mul_zero, zero_add, map_zero, LinearMap.add_apply,
      LinearMap.smul_apply, hω f, add_zero, LinearMap.zero_apply] at h1 h3
    have hb : b = 0 := (mul_eq_zero.1 h1).resolve_right hf
    subst hb
    try simp only [zero_mul, add_zero] at h3
    exact ⟨(mul_eq_zero.1 h3).resolve_right hf, rfl⟩
  let bs := basisOfLinearIndependentOfCardEqFinrank hli (by simp [h2])
  have hbs : ∀ i, bs i = ![e, f] i := fun i => coe_basisOfLinearIndependentOfCardEqFinrank hli _ ▸ rfl
  have hspan : ∀ v : E, v = bs.repr v 0 • e + bs.repr v 1 • f := by
    intro v
    conv_lhs => rw [← bs.sum_repr v]
    rw [Fin.sum_univ_two, hbs, hbs]; rfl
  set a := bs.repr (B e) 0
  set c := bs.repr (B e) 1
  set b := bs.repr (B f) 0
  set d := bs.repr (B f) 1
  have hBe : B e = a • e + c • f := hspan _
  have hBf : B f = b • e + d • f := hspan _
  have e1 := hB e e
  have e2 := hB f f
  have e3 := hB e f
  rw [hBe] at e1 e3
  rw [hBf] at e2 e3
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hω e, hω f, smul_eq_mul,
    mul_zero, zero_add, add_zero, hswap e f] at e1 e2 e3
  have two : (2 : K) ≠ 0 := two_ne_zero
  have hc : c = 0 := by
    have : (2 * c) * ω e f = 0 := by linear_combination -e1
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hf)).resolve_left two
  have hb : b = 0 := by
    have : (2 * b) * ω e f = 0 := by linear_combination e2
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hf)).resolve_left two
  have had : a = d := by
    have : (a - d) * ω e f = 0 := by linear_combination e3
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hf)
  refine ⟨a, LinearMap.ext fun v => ?_⟩
  rw [hspan v, map_add, map_smul, map_smul, hBe, hBf, hc, hb, ← had]
  simp only [zero_smul, add_zero, zero_add, LinearMap.smul_apply, Module.End.one_apply, smul_add, smul_smul,
    mul_comm]

end CommutingOps
