import P.QA.Forms

/-!
# QA/Eight — `lem:w3-first` (iv) and the vanishing of the first-order term of the second forms (w3-second.tex
l.104–158, `lem:w3-pole`, last display)

At a point `v` of maximal rank, with `b_D = b_E + 1`, `𝖡 = Σ_α B_{p_α,q_α}` of rank `b_E` on `H` and
`R = rad(𝖡|_H)`:

* `iv_one`: `S(n, r, Z_q r') = 0` for `r, r' ∈ R`, `q ∈ E_i` and `n` on list `i` arbitrary (not necessarily of sum
  zero) — each summand of (iv) vanishes;
* `first_order_zero`: `Σ_α [S(n_α, r, Z_α r') + S(p_α, r, w_α)] = 0` if
  `S(v, a, w_α) = S(n'_α, a, r') − S(l, a, Z_α r')` on `E`, `l ∈ K`. The left side is the derivative at `s = 0` of the
  second forms of `S` at the base `v + s l` in the directions `p_α + s n_α`, `q_α + s n'_α`.
-/

open Matrix Module Circle

noncomputable section

namespace QA

variable {m₁ m₂ m₃ : ℕ} {L : Type} [Field L] [Algebra ℂ L] [Algebra ℝ L] [CharZero L]
  {T : Trio m₁ m₂ m₃} {v : Idx m₁ m₂ m₃ → L} {N : ℕ}
  {i : Fin N → Fin 3} {p q : Fin N → Idx m₁ m₂ m₃ → L}
  {Z : Fin N → (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L)}

variable (M : MaxPt T v)
include M

/-- **(iv)**, one term -/
theorem MaxPt.iv_one (hd : ThetaData (S3 T) (EL m₁ m₂ m₃ L) ⊤ v p q Z)
    (hp : ∀ α, p α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ L) (hq : ∀ α, q α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ L)
    (hb : bDs T = bEs T + 1) (hrank : finrank L (HL T v) = bEs T + finrank L (Rset T v p Z))
    {i₀ : Fin 3} {n q₀ : Idx m₁ m₂ m₃ → L} (hn : n ∈ onList i₀)
    (hq₀ : q₀ ∈ onList i₀ ⊓ EL m₁ m₂ m₃ L) {Z₀ : (Idx m₁ m₂ m₃ → L) →ₗ[L] (Idx m₁ m₂ m₃ → L)}
    (hZ₀ : ∀ l ∈ KL T v, Z₀ l ∈ EL m₁ m₂ m₃ L)
    (hZ₀' : ∀ l ∈ KL T v, ∀ a ∈ EL m₁ m₂ m₃ L, S3 T v a (Z₀ l) = S3 T q₀ a l)
    {r r' : Idx m₁ m₂ m₃ → L} (hr : r ∈ Rset T v p Z) (hr' : r' ∈ Rset T v p Z) :
    S3 T n r (Z₀ r') = 0 := by
  have hpE : ∀ α, p α ∈ EL m₁ m₂ m₃ L := fun α => (hp α).2
  have hqE : ∀ α, q α ∈ EL m₁ m₂ m₃ L := fun α => (hq α).2
  obtain ⟨hrH, hrB⟩ := mem_Rset.mp hr
  obtain ⟨hr'H, -⟩ := mem_Rset.mp hr'
  have hrE := HL_le_EL hrH
  have hZE := hZ₀ r' (HL_le_KL hr'H)
  obtain ⟨l₀, hl₀, h0, hsum⟩ := M.exists_l0 hd hp hq hb hrank (fun j => listSum j n)
  -- the part of sum zero
  have hp₀ : n - lp i₀ l₀ ∈ onList i₀ ⊓ EL m₁ m₂ m₃ L := by
    refine ⟨Submodule.sub_mem _ hn (lp_mem_onList i₀ l₀), ?_⟩
    refine mem_E_iff_uvec.mpr (funext fun j => ?_)
    rw [uvec_eq_listSum, Pi.zero_apply, map_sub, listSum_lp]
    split_ifs with h
    · subst h; rw [hsum, sub_self]
    · rw [sub_zero]
      show ∑ u ∈ Finset.univ.filter (fun u => listOf u = j), n u = 0
      refine Finset.sum_eq_zero fun u hu => hn u ?_
      rw [(Finset.mem_filter.mp hu).2]; exact Ne.symm h
  have h1 : S3 T (n - lp i₀ l₀) r (Z₀ r') = 0 :=
    M.six hd hp hq hb hrank (HL_le_KL hrH)
      (fun h hh => by rw [← M.Bform_symm hd hpE hqE hh (HL_le_KL hrH)]; exact hrB h hh) hp₀ hq₀ hZ₀ hZ₀' hr'
  have hl₀r : l₀ ∈ KL T r := fun e he => M.HKE hrH hl₀ he
  have hrl : lp i₀ r ∈ onList i₀ ⊓ EL m₁ m₂ m₃ L := ⟨lp_mem_onList i₀ r, lp_mem_E i₀ hrE⟩
  have h2 : S3 T (lp i₀ l₀) r (Z₀ r') = 0 := by
    rw [S_swap12, S_lp hrE hl₀r i₀ hZE, S_swap12, neg_neg]
    exact M.six hd hp hq hb hrank hl₀ h0 hrl hq₀ hZ₀ hZ₀' hr'
  have e : n = (n - lp i₀ l₀) + lp i₀ l₀ := by abel
  rw [e, map_add, LinearMap.add_apply, LinearMap.add_apply, h1, h2, add_zero]

/-- **the first-order term vanishes on `R × R`** -/
theorem MaxPt.first_order_zero (hd : ThetaData (S3 T) (EL m₁ m₂ m₃ L) ⊤ v p q Z)
    (hp : ∀ α, p α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ L) (hq : ∀ α, q α ∈ onList (i α) ⊓ EL m₁ m₂ m₃ L)
    (hb : bDs T = bEs T + 1) (hrank : finrank L (HL T v) = bEs T + finrank L (Rset T v p Z))
    {n n' : Fin N → Idx m₁ m₂ m₃ → L} (hn : ∀ α, n α ∈ onList (i α)) (hn' : ∀ α, n' α ∈ onList (i α))
    {l : Idx m₁ m₂ m₃ → L} (hl : l ∈ KL T v)
    {r r' : Idx m₁ m₂ m₃ → L} (hr : r ∈ Rset T v p Z) (hr' : r' ∈ Rset T v p Z)
    {w : Fin N → Idx m₁ m₂ m₃ → L} (hw : ∀ α, w α ∈ EL m₁ m₂ m₃ L)
    (hw' : ∀ α, ∀ a ∈ EL m₁ m₂ m₃ L, S3 T v a (w α) = S3 T (n' α) a r' - S3 T l a (Z α r')) :
    ∑ α, (S3 T (n α) r (Z α r') + S3 T (p α) r (w α)) = 0 := by
  have hpE : ∀ α, p α ∈ EL m₁ m₂ m₃ L := fun α => (hp α).2
  have hqE : ∀ α, q α ∈ EL m₁ m₂ m₃ L := fun α => (hq α).2
  have hrH := (mem_Rset.mp hr).1
  have hr'H := (mem_Rset.mp hr').1
  have hrK := HL_le_KL hrH
  have hr'K := HL_le_KL hr'H
  choose Y hYE hYs using fun α => M.exists_Z₀ (hpE α) (hpE α)
  obtain ⟨Ar, hAr⟩ := M.exists_A hrK
  obtain ⟨Ar', hAr'⟩ := M.exists_A hr'K
  obtain ⟨Al, hAl⟩ := M.exists_A hl
  have h7 := M.seven hd hp hq hb hrank hr hr' hl hAr hAr' hAl
  rw [← neg_zero, ← h7, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hZE : Z α r' ∈ EL m₁ m₂ m₃ L := hd.memK α r' hr'K
  have hYrE := hYE α r hrK
  -- the two terms of (iv)
  have e1 : S3 T (n α) r (Z α r') = 0 :=
    M.iv_one hd hp hq hb hrank (hn α) (hq α) (fun l hl => hd.memK α l hl)
      (fun l hl a ha => hd.solK M α hl ha) hr hr'
  have e2 : S3 T (n' α) (Y α r) r' = 0 := by
    rw [S_swap23, neg_eq_zero]
    exact M.iv_one hd hp hq hb hrank (hn' α) (hp α) (hYE α) (hYs α) hr' hr
  -- `S(p, r, w) = S(v, Y r, w)`
  have e3 : S3 T (p α) r (w α) = S3 T v (Y α r) (w α) := by
    rw [S_swap23 (p α), ← hYs α r hrK (w α) (hw α), S_swap23 v (w α), neg_neg]
  -- `Y r + A_r p ∈ H`, `Z r' + A_{r'} q ∈ H`
  have hArp := (hAr (p α) (hpE α))
  have hAr'q := (hAr' (q α) (hqE α))
  have hH1 : Y α r + Ar (p α) ∈ HL T v := by
    refine mem_HL.mpr ⟨Submodule.add_mem _ hYrE hArp.1, fun e he => ?_⟩
    rw [map_add, LinearMap.add_apply, hArp.2 e he, S_swap23 v, hYs α r hrK e he, S_swap12 r, S_swap23 (p α) r e]
    ring
  have hH2 : Z α r' + Ar' (q α) ∈ HL T v := by
    refine mem_HL.mpr ⟨Submodule.add_mem _ hZE hAr'q.1, fun e he => ?_⟩
    rw [map_add, LinearMap.add_apply, hAr'q.2 e he, S_swap23 v, hd.solK M α hr'K he, S_swap12 r',
      S_swap23 (q α) r' e]
    ring
  have k1 : ∀ h ∈ HL T v, ∀ e ∈ EL m₁ m₂ m₃ L, S3 T l h e = 0 := fun h hh e he => by
    rw [S_swap12, M.HKE hh hl he, neg_zero]
  have e4 : S3 T l (Y α r) (Z α r') = S3 T v (Ar (p α)) (Al (Ar' (q α))) := by
    have a1 := k1 _ hH1 _ hZE
    have a2 := k1 _ hH2 _ hArp.1
    rw [map_add, LinearMap.add_apply] at a1 a2
    rw [← hAl.selfAdj hArp.1 hAr'q.1, (hAl _ hArp.1).2 _ hAr'q.1]
    have b1 := S_swap23 (T := T) l (Ar (p α)) (Z α r')
    have b2 := S_swap23 (T := T) l (Ar (p α)) (Ar' (q α))
    linear_combination a1 - b1 + a2 - b2
  rw [e1, zero_add, e3, hw' α _ hYrE, e2, zero_sub, e4]

end QA
