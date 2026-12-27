import P.Bridge.HalfA.Basic

-- ===== DenseCut =====

/-!
# DENSEFOUR, cut identities (DENSEFOUR l.19–27)

A lifted trio and a cut `N` with `D_i + a ≤ N` (all `i`), `2N < Q`, `N ≤ L_i`, where `Q = q' = P − q`,
`a = max(0, −1 − q)`, `m_i = Q − L_i`. Roles: side `i`, the others `i + 1`, `i + 2`.
Low part `S_i ∩ (−∞, N − m_i]`, middle `I_i = [N − m_i + 1, L_i − N − 1]`, high part (deficits `≤ N`).
Identity (1): `E_i = −a + (|H_{i+1}| − P⁺_{i+1}) + (|H_{i+2}| − P⁺_{i+2}) − g_i`.
-/

open Finset

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} (c : LiftCfg p)

/-- Avoidance for the roles `(i, i+1, i+2)`. -/
theorem avoid' (i : Fin 3) {x y z : ℤ} (hx : x ∈ c.S i) (hy : y ∈ c.S (i + 1)) (hz : z ∈ c.S (i + 2)) :
    ¬ ((p : ℤ) ∣ x + y + z - c.q) := by
  fin_cases i
  · exact c.avoid x hx y hy z hz
  · have := c.avoid z hz x hx y hy
    rwa [show z + x + y - c.q = x + y + z - c.q by ring] at this
  · have := c.avoid y hy z hz x hx
    rwa [show y + z + x - c.q = x + y + z - c.q by ring] at this

theorem fin3_ne1 (i : Fin 3) : i + 1 ≠ i := by fin_cases i <;> decide
theorem fin3_ne2 (i : Fin 3) : i + 2 ≠ i := by fin_cases i <;> decide
theorem fin3_ne12 (i : Fin 3) : i + 1 ≠ i + 2 := by fin_cases i <;> decide
theorem fin3_11 (i : Fin 3) : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
theorem fin3_12 (i : Fin 3) : i + 1 + 2 = i := by fin_cases i <;> decide
theorem fin3_21 (i : Fin 3) : i + 2 + 1 = i := by fin_cases i <;> decide
theorem fin3_22 (i : Fin 3) : i + 2 + 2 = i + 1 := by fin_cases i <;> decide

theorem L_nonneg' (i : Fin 3) : 0 ≤ c.L i := (c.sub i 0 (c.zero_mem i)).2

/-- `D i = L (i+1) + L (i+2) − p`. -/
theorem D_eq (i : Fin 3) : c.D i = c.L (i + 1) + c.L (i + 2) - p := by
  unfold D P; fin_cases i <;> simp <;> ring

/-- `E i = L i − p + |S (i+1)| + |S (i+2)|`. -/
theorem E_eq (i : Fin 3) : c.E i = c.L i - p + c.sz (i + 1) + c.sz (i + 2) := by
  unfold E r; fin_cases i <;> simp <;> ring

/-- `a = max(0, −1 − q)`. -/
def aa : ℤ := max 0 (-1 - c.q)

/-- `m i = Q − L i` with `Q = q'`. -/
def m (i : Fin 3) : ℤ := c.q' - c.L i

/-- `(q + 1)₊`. -/
def qp : ℤ := max 0 (c.q + 1)

/-- Low points through `q`. -/
def Sl (i : Fin 3) : Finset ℤ := (c.S i).filter (· ≤ c.q)

/-- `σ_i = (q+1)₊ − |S_{i+1} ∩ [0,q]| − |S_{i+2} ∩ [0,q]|`. -/
def sig (i : Fin 3) : ℤ := c.qp - (c.Sl (i + 1)).card - (c.Sl (i + 2)).card

/-- Low holes after `q`: holes of `S i` in `[(q+1)₊, N − m i]`. -/
def Pp (N : ℤ) (i : Fin 3) : ℤ := holes (c.S i) c.qp (N - c.m i)

/-- The middle domain `I i = [N − m i + 1, L i − N − 1]`. -/
def Imid (N : ℤ) (i : Fin 3) : Finset ℤ := Icc (N - c.m i + 1) (c.L i - N - 1)

/-- Middle reflection slack `d_i`. -/
def dd (N : ℤ) (i : Fin 3) : ℤ := (c.Imid N (i + 1)).card -
  ((c.S (i + 1)).filter (· ∈ c.Imid N (i + 1))).card - ((c.S (i + 2)).filter (· ∈ c.Imid N (i + 2))).card

/-- `g_i = σ_i + d_i`. -/
def gg (N : ℤ) (i : Fin 3) : ℤ := c.sig i + c.dd N i

/-- The cut hypotheses of DENSEFOUR (l.13–14). -/
structure Cut (N : ℤ) : Prop where
  hDnn : ∀ i, 0 ≤ c.D i
  hD : ∀ i, c.D i + c.aa ≤ N
  hQ : 2 * N < c.q'
  hL : ∀ i, N ≤ c.L i

variable {c}

theorem aa_nonneg : 0 ≤ c.aa := le_max_left _ _

theorem Cut.N_nonneg {N : ℤ} (hN : c.Cut N) : 0 ≤ N := by
  have := hN.hDnn 0; have := hN.hD 0; have := aa_nonneg (c := c); omega

theorem Cut.uu_nonneg {N : ℤ} (hN : c.Cut N) {h : ℤ} (hh : 0 < h) (i : Fin 3) :
    0 ≤ (c.D i + c.aa) / h := by
  have := hN.hDnn i; have := aa_nonneg (c := c)
  exact Int.ediv_nonneg (by omega) hh.le

theorem Cut.m_le {N : ℤ} (hN : c.Cut N) (i : Fin 3) : c.qp ≤ N - c.m i + 1 := by
  have := hN.hD i
  unfold qp m aa q' at *; unfold D at this
  omega

theorem sig_nonneg (i : Fin 3) : 0 ≤ c.sig i := by
  unfold sig qp
  rcases le_or_gt 0 c.q with hq | hq
  · have := disj_count (c.S (i + 1)) (c.S (i + 2)) c.q hq (fun y hy => (c.sub _ y hy).1)
      (fun z hz => (c.sub _ z hz).1)
      (fun y hy z hz h => c.avoid' i (c.zero_mem i) hy hz (by rw [show 0 + y + z - c.q = 0 by omega]; simp))
    unfold Sl; omega
  · have e : ∀ j, c.Sl j = ∅ := by
      intro j; unfold Sl; rw [filter_eq_empty_iff]; intro x hx; have := (c.sub j x hx).1; omega
    rw [e, e]; simp

theorem dd_nonneg {N : ℤ} (hN : c.Cut N) (i : Fin 3) : 0 ≤ c.dd N i := by
  classical
  have hDi := c.D_eq i
  set Y1 := (c.S (i + 1)).filter (· ∈ c.Imid N (i + 1))
  set Z1 := ((c.S (i + 2)).filter (· ∈ c.Imid N (i + 2))).image (fun z => p + c.q - c.L i - z)
  have hZ1 : Z1.card = ((c.S (i + 2)).filter (· ∈ c.Imid N (i + 2))).card :=
    card_image_of_injective _ (fun a b h => by simpa using h)
  have hm1 : c.m (i + 1) = c.q' - c.L (i + 1) := rfl
  have hm2 : c.m (i + 2) = c.q' - c.L (i + 2) := rfl
  have hq' : c.q' = c.L i + c.L (i + 1) + c.L (i + 2) - p - c.q := by
    unfold q' P; fin_cases i <;> simp <;> ring
  have hsub : Y1 ∪ Z1 ⊆ c.Imid N (i + 1) := by
    intro x hx
    simp only [Y1, Z1, mem_union, mem_filter, mem_image] at hx
    rcases hx with ⟨_, h⟩ | ⟨z, ⟨_, hz⟩, rfl⟩
    · exact h
    · simp only [Imid, mem_Icc] at hz ⊢
      rw [hm1]; rw [hm2] at hz; constructor <;> omega
  have hdisj : Disjoint Y1 Z1 := by
    rw [disjoint_left]; intro x hx hx'
    simp only [Y1, Z1, mem_filter, mem_image] at hx hx'
    obtain ⟨z, ⟨hz, _⟩, rfl⟩ := hx'
    exact c.avoid' i (c.L_mem i) hx.1 hz (by rw [show c.L i + (↑p + c.q - c.L i - z) + z - c.q = p by ring])
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hZ1] at this
  have hY1 : Y1.card = ((c.S (i + 1)).filter (· ∈ c.Imid N (i + 1))).card := rfl
  unfold dd; omega

/-- Size decomposition of a side by the cut. -/
theorem size_cut {N : ℤ} (hN : c.Cut N) (j : Fin 3) :
    c.sz j = (c.Sl j).card + (N - c.m j - c.qp + 1 - c.Pp N j) +
      ((c.S j).filter (· ∈ c.Imid N j)).card + (c.defic j 0 N).card := by
  classical
  have hmle := hN.m_le j
  have hQ := hN.hQ; have hL := hN.hL j
  have hmj : c.m j = c.q' - c.L j := rfl
  -- three pieces
  have e1 : (c.S j).card = ((c.S j).filter (· ≤ N - c.m j)).card +
      ((c.S j).filter (· ∈ c.Imid N j)).card + ((c.S j).filter (c.L j - N ≤ ·)).card := by
    have u1 := card_filter_add_card_filter_not (s := c.S j) (· ≤ N - c.m j)
    have u2 := card_filter_add_card_filter_not (s := (c.S j).filter (fun x => ¬ x ≤ N - c.m j))
      (· ∈ c.Imid N j)
    rw [filter_filter, filter_filter] at u2
    have f1 : (c.S j).filter (fun x => ¬ x ≤ N - c.m j ∧ x ∈ c.Imid N j) =
        (c.S j).filter (· ∈ c.Imid N j) := by
      apply filter_congr; intro x _; simp only [Imid, mem_Icc]; omega
    have f2 : (c.S j).filter (fun x => ¬ x ≤ N - c.m j ∧ x ∉ c.Imid N j) =
        (c.S j).filter (c.L j - N ≤ ·) := by
      apply filter_congr; intro x hx; have := c.sub j x hx; simp only [Imid, mem_Icc]; omega
    rw [f1, f2] at u2; omega
  -- high part = deficits through `N`
  have e2 : ((c.S j).filter (c.L j - N ≤ ·)).card = (c.defic j 0 N).card := by
    unfold defic
    rw [filter_image, card_image_of_injective _ (fun a b h => by simpa using h)]
    congr 1; apply filter_congr; intro x hx; have := c.sub j x hx; omega
  -- low part = through `q` plus `[(q+1)₊, N − m]`
  have e3 : ((c.S j).filter (· ≤ N - c.m j)).card = (c.Sl j).card +
      ((c.S j).filter (fun x => c.qp ≤ x ∧ x ≤ N - c.m j)).card := by
    unfold Sl
    have u := card_filter_add_card_filter_not (s := (c.S j).filter (· ≤ N - c.m j)) (· ≤ c.q)
    rw [filter_filter, filter_filter] at u
    have f1 : (c.S j).filter (fun x => x ≤ N - c.m j ∧ x ≤ c.q) = (c.S j).filter (· ≤ c.q) := by
      apply filter_congr; intro x hx; unfold qp at hmle; omega
    have f2 : (c.S j).filter (fun x => x ≤ N - c.m j ∧ ¬ x ≤ c.q) =
        (c.S j).filter (fun x => c.qp ≤ x ∧ x ≤ N - c.m j) := by
      apply filter_congr; intro x hx; have := c.sub j x hx; unfold qp; omega
    rw [f1, f2] at u; omega
  have e4 := strip_count (c.S j) c.qp (N - c.m j) hmle
  unfold Pp holes; unfold sz
  omega

/-- **Identity (1)** of DENSEFOUR. -/
theorem cut_identity {N : ℤ} (hN : c.Cut N) (i : Fin 3) :
    c.E i = -c.aa + ((c.defic (i + 1) 0 N).card - c.Pp N (i + 1)) +
      ((c.defic (i + 2) 0 N).card - c.Pp N (i + 2)) - c.gg N i := by
  have h1 := size_cut hN (i + 1)
  have h2 := size_cut hN (i + 2)
  have hE := c.E_eq i
  have hq' : c.q' = c.L i + c.L (i + 1) + c.L (i + 2) - p - c.q := by
    unfold q' P; fin_cases i <;> simp <;> ring
  have hI : ((c.Imid N (i + 1)).card : ℤ) = c.q' - 2 * N - 1 := by
    unfold Imid m; rw [Int.card_Icc]; have := hN.hQ; omega
  unfold gg dd sig at *
  unfold m at h1 h2
  unfold aa qp at *
  omega

end LiftCfg

end BridgePlan.HalfA

-- ===== DenseDiv =====

/-!
# DENSEFOUR, divisor bookkeeping (DENSEFOUR l.29–41)

If `h > 0` divides every upper deficit `≤ N` on all three sides: with `B = ⌊N/h⌋`,
`D_i + a = h u_i + o_i`, `C_i` the missing indices of `H_i` (units `h`), `F_i` the indices
`u_i < j ≤ B` with `hj − m_i ∈ S_i`, `b_i` the holes of `S_i` in `[(q+1)₊, N − m_i]` off the multiples:
`|H_i| = B + 1 − |C_i|`, `P⁺_i = B − u_i − |F_i| + b_i`, `F_i ⊆ C_{i+1} ∩ C_{i+2}`, and the budgets
`(h−1) u_i − U + z_i + Z₀ + g_{i+1} + g_{i+2} + e_i + o_i = 1 − a` with `z_i = |C_i| + b_i − |F_i|`.
-/

open Finset

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} (c : LiftCfg p) (N h : ℤ)

/-- All deficits `≤ N` are multiples of `h`. -/
def DivCut : Prop := ∀ i, ∀ v ∈ c.defic i 0 N, h ∣ v

def uu (i : Fin 3) : ℤ := (c.D i + c.aa) / h
def oo (i : Fin 3) : ℤ := (c.D i + c.aa) % h
def Cm (i : Fin 3) : Finset ℤ := (Icc 0 (N / h)).filter (fun j => h * j ∉ c.defic i 0 N)
def Fm (i : Fin 3) : Finset ℤ := (Icc (c.uu h i + 1) (N / h)).filter (fun j => h * j - c.m i ∈ c.S i)
def bb (i : Fin 3) : ℤ :=
  ((Icc c.qp (N - c.m i)).filter (fun x => x ∉ c.S i ∧ ¬ h ∣ c.m i + x)).card
def zz (i : Fin 3) : ℤ := (c.Cm N h i).card + c.bb N h i - (c.Fm N h i).card
def ee (i : Fin 3) : ℤ := c.sz i - c.r - 3

variable {c N h}

theorem m_add_qp (i : Fin 3) : c.m i + c.qp = c.D i + c.aa + 1 := by
  unfold m qp aa q' D; omega

theorem card_defic_div (hh : 0 < h) (hN0 : 0 ≤ N) (hdiv : c.DivCut N h) (i : Fin 3) :
    ((c.defic i 0 N).card : ℤ) = N / h + 1 - (c.Cm N h i).card := by
  classical
  have e1 : (c.defic i 0 N).card = ((Icc 0 (N / h)).filter (fun j => h * j ∈ c.defic i 0 N)).card := by
    symm
    apply card_bij (fun j _ => h * j)
    · intro j hj; exact (mem_filter.1 hj).2
    · intro a _ b _ hab; exact mul_left_cancel₀ hh.ne' hab
    · intro v hv
      obtain ⟨k, rfl⟩ := hdiv i v hv
      have hv' := hv; simp only [defic, mem_filter] at hv'
      refine ⟨k, mem_filter.2 ⟨mem_Icc.2 ⟨?_, ?_⟩, hv⟩, rfl⟩
      · nlinarith [hv'.2.1]
      · exact (Int.le_ediv_iff_mul_le hh).2 (by linarith [hv'.2.2])
  have e2 := card_filter_add_card_filter_not (s := Icc 0 (N / h)) (fun j => h * j ∈ c.defic i 0 N)
  have e3 : ((Icc 0 (N / h)).card : ℤ) = N / h + 1 := by
    rw [Int.card_Icc]; have : 0 ≤ N / h := Int.ediv_nonneg hN0 hh.le; omega
  unfold Cm; rw [e1]; omega

theorem uu_le (hh : 0 < h) (hN : c.Cut N) (i : Fin 3) : c.uu h i ≤ N / h := by
  unfold uu
  exact Int.ediv_le_ediv hh (hN.hD i)

theorem Pp_div (hh : 0 < h) (hN : c.Cut N) (i : Fin 3) :
    c.Pp N i = N / h - c.uu h i - (c.Fm N h i).card + c.bb N h i := by
  classical
  have hmq := m_add_qp (c := c) i
  have hdo : c.D i + c.aa = h * c.uu h i + c.oo h i := (Int.mul_ediv_add_emod _ _).symm
  have ho0 : 0 ≤ c.oo h i := Int.emod_nonneg _ hh.ne'
  have ho1 : c.oo h i < h := Int.emod_lt_of_pos _ hh
  have hu := uu_le hh hN i
  have hB : h * (N / h) ≤ N := Int.mul_ediv_self_le hh.ne'
  have hB' : N < h * (N / h + 1) := by
    have := Int.lt_mul_ediv_self_add (x := N) hh; linarith
  unfold Pp holes bb
  -- split the holes by divisibility of `m + x`
  have s1 := card_filter_add_card_filter_not
    (s := (Icc c.qp (N - c.m i)).filter (· ∉ c.S i)) (fun x => h ∣ c.m i + x)
  rw [filter_filter, filter_filter] at s1
  -- holes at multiples ↔ indices in `[u+1, B]` not in `F`
  have e1 : ((Icc c.qp (N - c.m i)).filter (fun x => x ∉ c.S i ∧ h ∣ c.m i + x)).card =
      ((Icc (c.uu h i + 1) (N / h)).filter (fun j => h * j - c.m i ∉ c.S i)).card := by
    symm
    apply card_bij (fun j _ => h * j - c.m i)
    · intro j hj
      simp only [mem_filter, mem_Icc] at hj ⊢
      refine ⟨⟨?_, ?_⟩, hj.2, ⟨j, by ring⟩⟩
      · nlinarith
      · nlinarith
    · intro a _ b _ hab; exact mul_left_cancel₀ hh.ne' (by linarith)
    · intro x hx
      simp only [mem_filter, mem_Icc] at hx
      obtain ⟨⟨hx1, hx2⟩, hxS, ⟨k, hk⟩⟩ := hx
      refine ⟨k, ?_, by linarith⟩
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨?_, ?_⟩, by rw [show h * k - c.m i = x by linarith]; exact hxS⟩
      · by_contra hlt; push Not at hlt
        have : h * k ≤ h * c.uu h i := mul_le_mul_of_nonneg_left (by omega) hh.le
        omega
      · by_contra hlt; push Not at hlt
        have : h * (N / h + 1) ≤ h * k := mul_le_mul_of_nonneg_left (by omega) hh.le
        omega
  have e2 := card_filter_add_card_filter_not (s := Icc (c.uu h i + 1) (N / h))
    (fun j => h * j - c.m i ∈ c.S i)
  have e3 : ((Icc (c.uu h i + 1) (N / h)).card : ℤ) = N / h - c.uu h i := by
    rw [Int.card_Icc]; omega
  have e4 : (Icc c.qp (N - c.m i)).filter (fun x => x ∉ c.S i ∧ ¬ h ∣ c.m i + x) =
      (Icc c.qp (N - c.m i)).filter (fun x => x ∉ c.S i ∧ ¬ h ∣ c.m i + x) := rfl
  unfold Fm
  omega

theorem Fm_sub_Cm (hh : 0 < h) (hN : c.Cut N) (i : Fin 3) :
    c.Fm N h i ⊆ c.Cm N h (i + 1) ∧ c.Fm N h i ⊆ c.Cm N h (i + 2) := by
  have hu := uu_le hh hN i
  have hD := c.D_eq i
  have hmi : c.m i = c.q' - c.L i := rfl
  have hq' : c.q' = c.L i + c.L (i + 1) + c.L (i + 2) - p - c.q := by
    unfold q' P; fin_cases i <;> simp <;> ring
  have hL1 := c.L_mem (i + 1); have hL2 := c.L_mem (i + 2)
  have z1 : (0 : ℤ) ∈ c.defic (i + 1) 0 N := by
    simp only [defic, mem_filter, mem_image]; exact ⟨⟨_, hL1, by ring⟩, le_refl _, by
      exact hN.N_nonneg⟩
  have z2 : (0 : ℤ) ∈ c.defic (i + 2) 0 N := by
    simp only [defic, mem_filter, mem_image]; exact ⟨⟨_, hL2, by ring⟩, le_refl _, by
      exact hN.N_nonneg⟩
  have hu0 : 0 ≤ c.uu h i := hN.uu_nonneg hh i
  constructor
  · intro j hj
    simp only [Fm, Cm, mem_filter, mem_Icc] at hj ⊢
    refine ⟨⟨by omega, hj.1.2⟩, fun hin => ?_⟩
    simp only [defic, mem_filter, mem_image] at hin
    obtain ⟨⟨y, hy, hyv⟩, -, -⟩ := hin
    exact c.avoid' i hj.2 hy hL2 (by rw [show h * j - c.m i + y + c.L (i + 2) - c.q = p by omega])
  · intro j hj
    simp only [Fm, Cm, mem_filter, mem_Icc] at hj ⊢
    refine ⟨⟨by omega, hj.1.2⟩, fun hin => ?_⟩
    simp only [defic, mem_filter, mem_image] at hin
    obtain ⟨⟨z, hz, hzv⟩, -, -⟩ := hin
    exact c.avoid' i hj.2 hL1 hz (by rw [show h * j - c.m i + c.L (i + 1) + z - c.q = p by omega])

/-- `E_i = 2 − a + u_{i+1} + u_{i+2} − z_{i+1} − z_{i+2} − g_i`. -/
theorem E_div (hh : 0 < h) (hN : c.Cut N) (hdiv : c.DivCut N h) (i : Fin 3) :
    c.E i = 2 - c.aa + c.uu h (i + 1) + c.uu h (i + 2) - c.zz N h (i + 1) - c.zz N h (i + 2)
      - c.gg N i := by
  have hN0 : 0 ≤ N := hN.N_nonneg
  have h1 := cut_identity hN i
  rw [card_defic_div hh hN0 hdiv, card_defic_div hh hN0 hdiv, Pp_div hh hN, Pp_div hh hN] at h1
  unfold zz; linarith

/-- `D_i = E_{i+1} + E_{i+2} − 3 − e_i`. -/
theorem D_from_E (i : Fin 3) : c.D i = c.E (i + 1) + c.E (i + 2) - 3 - c.ee i := by
  rw [c.E_eq (i + 1), c.E_eq (i + 2), c.D_eq i]
  unfold ee r sz
  fin_cases i <;> simp <;> ring

/-- **Individual budget** (DENSEFOUR l.37). -/
theorem budget (hh : 0 < h) (hN : c.Cut N) (hdiv : c.DivCut N h) (i : Fin 3) :
    (h - 1) * c.uu h i - (c.uu h 0 + c.uu h 1 + c.uu h 2) + c.zz N h i +
      (c.zz N h 0 + c.zz N h 1 + c.zz N h 2) + c.gg N (i + 1) + c.gg N (i + 2) + c.ee i + c.oo h i
      = 1 - c.aa := by
  have hD := D_from_E (c := c) i
  have e1 := E_div hh hN hdiv (i + 1)
  have e2 := E_div hh hN hdiv (i + 2)
  rw [fin3_11, fin3_12] at e1
  rw [fin3_21, fin3_22] at e2
  have hdo : c.D i + c.aa = h * c.uu h i + c.oo h i := (Int.mul_ediv_add_emod _ _).symm
  have hsum : ∀ f : Fin 3 → ℤ, f 0 + f 1 + f 2 = f i + f (i + 1) + f (i + 2) := by
    intro f; fin_cases i <;> simp <;> ring
  rw [hsum (c.uu h), hsum (c.zz N h)]
  linarith

end LiftCfg

end BridgePlan.HalfA

-- ===== DenseFourArith =====

/-!
# DENSEFOUR, the last possible divisor (DENSEFOUR l.43–55): arithmetic part

From the budgets: no common divisor `h ≥ 5`; at `h = 4` all `C_i, F_i` are empty, all `b_i = 0`, and
for some `i`: `D_{i+1} = D_{i+2}`, `g_{i+1} = g_{i+2} = 0`, and either `e_{i+1} = e_{i+2} = 0` or
`e_i = 0, e_{i+1} = e_{i+2} = 1`. Inputs: `e_i ≥ 0`, `Σ e` even, `Σ D` odd, and (LASTHOLE) `u_i ≥ 2` on a
side of maximal size.
-/

open Finset

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N h : ℤ}

theorem zz_sum_nonneg (hh : 0 < h) (hN : c.Cut N) :
    0 ≤ c.zz N h 0 + c.zz N h 1 + c.zz N h 2 := by
  have f0 := card_le_card (Fm_sub_Cm (c := c) hh hN 0).1
  have f1 := card_le_card (Fm_sub_Cm (c := c) hh hN 1).1
  have f2 := card_le_card (Fm_sub_Cm (c := c) hh hN 2).1
  have b0 : 0 ≤ c.bb N h 0 := Int.natCast_nonneg _
  have b1 : 0 ≤ c.bb N h 1 := Int.natCast_nonneg _
  have b2 : 0 ≤ c.bb N h 2 := Int.natCast_nonneg _
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl] at f0 f1 f2
  unfold zz; omega

theorem gg_nonneg (hN : c.Cut N) (i : Fin 3) : 0 ≤ c.gg N i := by
  have := sig_nonneg (c := c) i; have := dd_nonneg hN i; unfold gg; omega

theorem oo_nonneg (hh : 0 < h) (i : Fin 3) : 0 ≤ c.oo h i := Int.emod_nonneg _ hh.ne'

/-- Sum of the three budgets (DENSEFOUR (2)). -/
theorem budget_sum (hh : 0 < h) (hN : c.Cut N) (hdiv : c.DivCut N h) :
    (h - 4) * (c.uu h 0 + c.uu h 1 + c.uu h 2) + 4 * (c.zz N h 0 + c.zz N h 1 + c.zz N h 2) +
      2 * (c.gg N 0 + c.gg N 1 + c.gg N 2) + (c.ee 0 + c.ee 1 + c.ee 2) +
      (c.oo h 0 + c.oo h 1 + c.oo h 2) = 3 - 3 * c.aa := by
  have b0 := budget hh hN hdiv 0
  have b1 := budget hh hN hdiv 1
  have b2 := budget hh hN hdiv 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at b0 b1 b2
  linarith

/-- Hypotheses on sizes used by DENSEFOUR. -/
structure SizeHyp (c : LiftCfg p) (h : ℤ) : Prop where
  e_nonneg : ∀ i, 0 ≤ c.ee i
  e_even : Even (c.ee 0 + c.ee 1 + c.ee 2)
  D_odd : Odd (c.D 0 + c.D 1 + c.D 2)
  lasthole : ∀ i, (∀ j, c.sz j ≤ c.sz i) → 2 ≤ c.uu h i

theorem exists_max (c : LiftCfg p) : ∃ i, ∀ j, c.sz j ≤ c.sz i := by
  rcases le_total (c.sz 0) (c.sz 1) with h01 | h10
  · rcases le_total (c.sz 1) (c.sz 2) with h12 | h21
    · exact ⟨2, fun j => by fin_cases j <;> simp <;> omega⟩
    · exact ⟨1, fun j => by fin_cases j <;> simp <;> omega⟩
  · rcases le_total (c.sz 0) (c.sz 2) with h02 | h20
    · exact ⟨2, fun j => by fin_cases j <;> simp <;> omega⟩
    · exact ⟨0, fun j => by fin_cases j <;> simp <;> omega⟩

theorem U_plus_E (hh : 0 < h) (hN : c.Cut N) (hS : c.SizeHyp h) :
    4 ≤ (c.uu h 0 + c.uu h 1 + c.uu h 2) + (c.ee 0 + c.ee 1 + c.ee 2) := by
  have u0 : 0 ≤ c.uu h 0 := hN.uu_nonneg hh 0; have u1 : 0 ≤ c.uu h 1 := hN.uu_nonneg hh 1
  have u2 : 0 ≤ c.uu h 2 := hN.uu_nonneg hh 2
  have e0 := hS.e_nonneg 0; have e1 := hS.e_nonneg 1; have e2 := hS.e_nonneg 2
  obtain ⟨i, hi⟩ := exists_max c
  have hui := hS.lasthole i hi
  obtain ⟨k, hk⟩ := hS.e_even
  have hu : ∀ j, c.uu h j = (c.D j + c.aa) / h := fun j => rfl
  by_cases hE : c.ee 0 + c.ee 1 + c.ee 2 = 0
  · -- all sizes equal, all maximal
    have hall : ∀ j, ∀ l, c.sz l ≤ c.sz j := by
      intro j l; unfold ee at e0 e1 e2 hE
      fin_cases j <;> fin_cases l <;> simp <;> omega
    have := hS.lasthole 0 (hall 0); have := hS.lasthole 1 (hall 1); have := hS.lasthole 2 (hall 2)
    omega
  · fin_cases i <;> simp at hui <;> omega

/-- No common divisor `h ≥ 5`; at `h = 4` the total missing-count `Z₀` vanishes. -/
theorem h_eq_four (hh : 4 ≤ h) (hN : c.Cut N) (hdiv : c.DivCut N h) (hS : c.SizeHyp h) :
    h = 4 ∧ c.zz N h 0 + c.zz N h 1 + c.zz N h 2 = 0 := by
  have hh0 : 0 < h := by omega
  have hsum := budget_sum hh0 hN hdiv
  have hz := zz_sum_nonneg hh0 hN
  have g0 := gg_nonneg hN 0; have g1 := gg_nonneg hN 1; have g2 := gg_nonneg hN 2
  have o0 := oo_nonneg (c := c) hh0 0; have o1 := oo_nonneg (c := c) hh0 1
  have o2 := oo_nonneg (c := c) hh0 2
  have e0 := hS.e_nonneg 0; have e1 := hS.e_nonneg 1; have e2 := hS.e_nonneg 2
  have ha := aa_nonneg (c := c)
  have hUE := U_plus_E hh0 hN hS
  have u0 : 0 ≤ c.uu h 0 := hN.uu_nonneg hh0 0; have u1 : 0 ≤ c.uu h 1 := hN.uu_nonneg hh0 1
  have u2 : 0 ≤ c.uu h 2 := hN.uu_nonneg hh0 2
  have hU : (h - 4) * (c.uu h 0 + c.uu h 1 + c.uu h 2) ≥ 0 := by
    apply mul_nonneg <;> omega
  by_cases h4 : h = 4
  · subst h4; constructor
    · rfl
    · simp at hsum; omega
  · exfalso
    have : (h - 4) * (c.uu h 0 + c.uu h 1 + c.uu h 2) ≥ (c.uu h 0 + c.uu h 1 + c.uu h 2) := by
      have : (1 : ℤ) ≤ h - 4 := by omega
      nlinarith
    linarith

end LiftCfg

end BridgePlan.HalfA

-- ===== DenseFourCases =====

/-!
# DENSEFOUR at divisor four (DENSEFOUR l.47–55)

`Z₀ = 0` forces `F_i = C_{i+1}`; the inclusions make all six sets equal, and a least common index
`j > max u ≥ 2` gives `4 + 4(j−1) = 4j`, a forbidden triple: all are empty, all `b_i = 0`. The budgets
then leave the cases `(v_i) = (0,0,0), (3,0,0), (1,1,1)` up to rotation.
-/

open Finset

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N : ℤ}

theorem four_empty (hN : c.Cut N) (hdiv : c.DivCut N 4) (hS : c.SizeHyp 4)
    (hz : c.zz N 4 0 + c.zz N 4 1 + c.zz N 4 2 = 0) :
    (∀ i, c.Cm N 4 i = ∅) ∧ (∀ i, c.Fm N 4 i = ∅) ∧ ∀ i, c.bb N 4 i = 0 := by
  have h4 : (0 : ℤ) < 4 := by norm_num
  have s0 := Fm_sub_Cm (c := c) h4 hN 0
  have s1 := Fm_sub_Cm (c := c) h4 hN 1
  have s2 := Fm_sub_Cm (c := c) h4 hN 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at s0 s1 s2
  have f0 := card_le_card s0.1; have f1 := card_le_card s1.1; have f2 := card_le_card s2.1
  have b0 : 0 ≤ c.bb N 4 0 := Int.natCast_nonneg _
  have b1 : 0 ≤ c.bb N 4 1 := Int.natCast_nonneg _
  have b2 : 0 ≤ c.bb N 4 2 := Int.natCast_nonneg _
  unfold zz at hz
  have e0 : c.Fm N 4 0 = c.Cm N 4 1 := eq_of_subset_of_card_le s0.1 (by omega)
  have e1 : c.Fm N 4 1 = c.Cm N 4 2 := eq_of_subset_of_card_le s1.1 (by omega)
  have e2 : c.Fm N 4 2 = c.Cm N 4 0 := eq_of_subset_of_card_le s2.1 (by omega)
  have hb : ∀ i, c.bb N 4 i = 0 := by intro i; fin_cases i <;> simp <;> omega
  -- all six sets equal
  have a01 : c.Fm N 4 0 ⊆ c.Fm N 4 1 := e1 ▸ s0.2
  have a12 : c.Fm N 4 1 ⊆ c.Fm N 4 2 := e2 ▸ s1.2
  have a20 : c.Fm N 4 2 ⊆ c.Fm N 4 0 := e0 ▸ s2.2
  have E01 : c.Fm N 4 0 = c.Fm N 4 1 := Subset.antisymm a01 (a12.trans a20)
  have E12 : c.Fm N 4 1 = c.Fm N 4 2 := Subset.antisymm a12 (a20.trans a01)
  -- emptiness
  have hF0 : c.Fm N 4 0 = ∅ := by
    by_contra hne
    have hne' : (c.Fm N 4 0).Nonempty := nonempty_iff_ne_empty.2 hne
    set j := (c.Fm N 4 0).min' hne'
    have hj0 : j ∈ c.Fm N 4 0 := min'_mem _ _
    have hj1 : j ∈ c.Fm N 4 1 := E01 ▸ hj0
    have hj2 : j ∈ c.Fm N 4 2 := E12 ▸ hj1
    obtain ⟨i0, hi0⟩ := exists_max c
    have hu := hS.lasthole i0 hi0
    have hji : ∀ i, j ∈ c.Fm N 4 i → c.uu 4 i + 1 ≤ j ∧ j ≤ N / 4 := by
      intro i hi; simp only [Fm, mem_filter, mem_Icc] at hi; exact hi.1
    have hj3 : 3 ≤ j := by
      fin_cases i0
      · have := hji 0 hj0; simp at hu; omega
      · have := hji 1 hj1; simp at hu; omega
      · have := hji 2 hj2; simp at hu; omega
    have hjB := (hji 0 hj0).2
    have hmin : ∀ k ∈ c.Fm N 4 0, j ≤ k := fun k hk => min'_le _ _ hk
    -- `1 ∉ C₁`, `j − 1 ∉ C₂`
    have h1 : (4 : ℤ) * 1 ∈ c.defic 1 0 N := by
      by_contra hn
      have : (1 : ℤ) ∈ c.Cm N 4 1 := by
        simp only [Cm, mem_filter, mem_Icc]; exact ⟨⟨by norm_num, by omega⟩, hn⟩
      rw [← e0] at this; have := hmin 1 this; omega
    have h2 : (4 : ℤ) * (j - 1) ∈ c.defic 2 0 N := by
      by_contra hn
      have : j - 1 ∈ c.Cm N 4 2 := by
        simp only [Cm, mem_filter, mem_Icc]; exact ⟨⟨by omega, by omega⟩, hn⟩
      rw [← e1, ← E01] at this; have := hmin _ this; omega
    simp only [defic, mem_filter, mem_image] at h1 h2
    obtain ⟨⟨y, hy, hyv⟩, -⟩ := h1
    obtain ⟨⟨z, hz, hzv⟩, -⟩ := h2
    have hx : 4 * j - c.m 0 ∈ c.S 0 := by simp only [Fm, mem_filter] at hj0; exact hj0.2
    have hm0 : c.m 0 = c.q' - c.L 0 := rfl
    have hq' : c.q' = c.L 0 + c.L 1 + c.L 2 - p - c.q := rfl
    exact c.avoid _ hx y hy z hz (by
      rw [show 4 * j - c.m 0 + y + z - c.q = p by omega])
  have hFall : ∀ i, c.Fm N 4 i = ∅ := by
    intro i; fin_cases i
    · exact hF0
    · simp; rw [← E01]; exact hF0
    · simp; rw [← E12, ← E01]; exact hF0
  refine ⟨fun i => ?_, hFall, hb⟩
  fin_cases i
  · simp; rw [← e2]; exact hFall 2
  · simp; rw [← e0]; exact hFall 0
  · simp; rw [← e1]; exact hFall 1

set_option maxHeartbeats 4000000 in
theorem four_arith (u0 u1 u2 o0 o1 o2 g0 g1 g2 e0 e1 e2 a k : ℤ)
    (ho0 : 0 ≤ o0) (ho1 : 0 ≤ o1) (ho2 : 0 ≤ o2)
    (hg0 : 0 ≤ g0) (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2) (he0 : 0 ≤ e0) (he1 : 0 ≤ e1) (he2 : 0 ≤ e2)
    (ha : 0 ≤ a)
    (b0 : 3 * u0 - (u0 + u1 + u2) + g1 + g2 + e0 + o0 = 1 - a)
    (b1 : 3 * u1 - (u0 + u1 + u2) + g2 + g0 + e1 + o1 = 1 - a)
    (b2 : 3 * u2 - (u0 + u1 + u2) + g0 + g1 + e2 + o2 = 1 - a)
    (hD : (4 * u0 + o0 - a) + (4 * u1 + o1 - a) + (4 * u2 + o2 - a) = 2 * k + 1) :
    (4 * u1 + o1 = 4 * u2 + o2 ∧ g1 = 0 ∧ g2 = 0 ∧ ((e1 = 0 ∧ e2 = 0) ∨ (e0 = 0 ∧ e1 = 1 ∧ e2 = 1))) ∨
    (4 * u2 + o2 = 4 * u0 + o0 ∧ g2 = 0 ∧ g0 = 0 ∧ ((e2 = 0 ∧ e0 = 0) ∨ (e1 = 0 ∧ e2 = 1 ∧ e0 = 1))) ∨
    (4 * u0 + o0 = 4 * u1 + o1 ∧ g0 = 0 ∧ g1 = 0 ∧ ((e0 = 0 ∧ e1 = 0) ∨ (e2 = 0 ∧ e0 = 1 ∧ e1 = 1))) := by
  have hsum : (g1 + g2 + e0 + o0) + (g2 + g0 + e1 + o1) + (g0 + g1 + e2 + o2) = 3 - 3 * a := by linarith
  have h01 : (g1 + g2 + e0 + o0) - (g2 + g0 + e1 + o1) = 3 * (u1 - u0) := by linarith
  have h12 : (g2 + g0 + e1 + o1) - (g0 + g1 + e2 + o2) = 3 * (u2 - u1) := by linarith
  obtain ⟨v0, hv0⟩ : ∃ v, v = g1 + g2 + e0 + o0 := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ v, v = g2 + g0 + e1 + o1 := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ v, v = g0 + g1 + e2 + o2 := ⟨_, rfl⟩
  rw [← hv0, ← hv1, ← hv2] at hsum
  rw [← hv0, ← hv1] at h01
  rw [← hv1, ← hv2] at h12
  have hv0n : 0 ≤ v0 := by omega
  have hv1n : 0 ≤ v1 := by omega
  have hv2n : 0 ≤ v2 := by omega
  have ha1 : a = 0 ∨ a = 1 := by omega
  rcases ha1 with rfl | rfl
  · have hb0 : v0 ≤ 3 := by omega
    have hb1 : v1 ≤ 3 := by omega
    have hv2e : v2 = 3 - v0 - v1 := by omega
    subst hv2e
    interval_cases v0 <;> interval_cases v1
    all_goals omega
  · have : v0 = 0 := by omega
    have : v1 = 0 := by omega
    have : v2 = 0 := by omega
    left; omega

set_option maxHeartbeats 1000000 in
/-- The three cases at divisor four. -/
theorem four_cases (hN : c.Cut N) (hdiv : c.DivCut N 4) (hS : c.SizeHyp 4)
    (hz : c.zz N 4 0 + c.zz N 4 1 + c.zz N 4 2 = 0) :
    ∃ i : Fin 3, c.D (i + 1) = c.D (i + 2) ∧ c.gg N (i + 1) = 0 ∧ c.gg N (i + 2) = 0 ∧
      ((c.ee (i + 1) = 0 ∧ c.ee (i + 2) = 0) ∨ (c.ee i = 0 ∧ c.ee (i + 1) = 1 ∧ c.ee (i + 2) = 1)) := by
  have h4 : (0 : ℤ) < 4 := by norm_num
  obtain ⟨hC, hF, hb⟩ := four_empty hN hdiv hS hz
  have hz0 : ∀ i, c.zz N 4 i = 0 := by intro i; unfold zz; rw [hC i, hF i, hb i]; simp
  have b0 := budget h4 hN hdiv 0
  have b1 := budget h4 hN hdiv 1
  have b2 := budget h4 hN hdiv 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, hz0] at b0 b1 b2
  have g0 := gg_nonneg hN 0; have g1 := gg_nonneg hN 1; have g2 := gg_nonneg hN 2
  have o0 := oo_nonneg (c := c) h4 0; have o1 := oo_nonneg (c := c) h4 1
  have o2 := oo_nonneg (c := c) h4 2
  have o0' : c.oo 4 0 < 4 := Int.emod_lt_of_pos _ h4
  have o1' : c.oo 4 1 < 4 := Int.emod_lt_of_pos _ h4
  have o2' : c.oo 4 2 < 4 := Int.emod_lt_of_pos _ h4
  have e0 := hS.e_nonneg 0; have e1 := hS.e_nonneg 1; have e2 := hS.e_nonneg 2
  have ha := aa_nonneg (c := c)
  have d0 : c.D 0 + c.aa = 4 * c.uu 4 0 + c.oo 4 0 := (Int.mul_ediv_add_emod _ _).symm
  have d1 : c.D 1 + c.aa = 4 * c.uu 4 1 + c.oo 4 1 := (Int.mul_ediv_add_emod _ _).symm
  have d2 : c.D 2 + c.aa = 4 * c.uu 4 2 + c.oo 4 2 := (Int.mul_ediv_add_emod _ _).symm
  obtain ⟨k, hk⟩ := hS.D_odd
  have b0' : 3 * c.uu 4 0 - (c.uu 4 0 + c.uu 4 1 + c.uu 4 2) + c.gg N 1 + c.gg N 2 + c.ee 0 +
      c.oo 4 0 = 1 - c.aa := by linarith
  have b1' : 3 * c.uu 4 1 - (c.uu 4 0 + c.uu 4 1 + c.uu 4 2) + c.gg N 2 + c.gg N 0 + c.ee 1 +
      c.oo 4 1 = 1 - c.aa := by linarith
  have b2' : 3 * c.uu 4 2 - (c.uu 4 0 + c.uu 4 1 + c.uu 4 2) + c.gg N 0 + c.gg N 1 + c.ee 2 +
      c.oo 4 2 = 1 - c.aa := by linarith
  have hD' : (4 * c.uu 4 0 + c.oo 4 0 - c.aa) + (4 * c.uu 4 1 + c.oo 4 1 - c.aa) +
      (4 * c.uu 4 2 + c.oo 4 2 - c.aa) = 2 * k + 1 := by linarith
  have key := four_arith (c.uu 4 0) (c.uu 4 1) (c.uu 4 2) (c.oo 4 0) (c.oo 4 1) (c.oo 4 2)
    (c.gg N 0) (c.gg N 1) (c.gg N 2) (c.ee 0) (c.ee 1) (c.ee 2) c.aa k o0 o1 o2 g0 g1 g2 e0 e1 e2 ha
    b0' b1' b2' hD'
  rcases key with ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩ | ⟨k1, k2, k3, k4⟩
  · exact ⟨0, by show c.D 1 = c.D 2; linarith, k2, k3, k4⟩
  · exact ⟨1, by show c.D 2 = c.D 0; linarith, k2, k3, k4⟩
  · exact ⟨2, by show c.D 0 = c.D 1; linarith, k2, k3, k4⟩

end LiftCfg

end BridgePlan.HalfA

-- ===== DenseFourSame =====

/-!
# DENSEFOUR: the two sides coincide (DENSEFOUR l.55)

At divisor four with all `C, F` empty, all `b = 0`, `D_{i+1} = D_{i+2}` and `g_{i+1} = g_{i+2} = 0`,
the lifted sides `S_{i+1}` and `S_{i+2}` are equal: equal diameters; through `q` and in the middle
both are the exact reflected complement of `S_i`; after `q` in the low part both are the positions with
`m + x ≢ 0 (mod 4)`; the high parts are all multiples of four.
-/

open Finset

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N h : ℤ}

/-- Two disjoint subsets of `I` filling it: membership in one is non-membership in the other. -/
theorem mem_iff_of_fill {A B I : Finset ℤ} (hA : A ⊆ I) (hB : B ⊆ I) (hd : Disjoint A B)
    (hc : A.card + B.card = I.card) : ∀ x ∈ I, x ∈ A ↔ x ∉ B := by
  have hu : A ∪ B = I := eq_of_subset_of_card_le (union_subset hA hB)
    (by rw [card_union_of_disjoint hd]; omega)
  intro x hx
  constructor
  · intro ha hb; exact disjoint_left.1 hd ha hb
  · intro hb; rw [← hu] at hx; rcases mem_union.1 hx with h | h
    · exact h
    · exact absurd h hb

/-- `σ_i = 0`: through `q`, side `i+1` is the reflected complement of side `i+2`. -/
theorem sig_zero_iff (hq : 0 ≤ c.q) (i : Fin 3) (h0 : c.sig i = 0) (x : ℤ) (hx0 : 0 ≤ x)
    (hxq : x ≤ c.q) : x ∈ c.S (i + 1) ↔ c.q - x ∉ c.S (i + 2) := by
  set A := c.Sl (i + 1)
  set B := (c.Sl (i + 2)).image (fun z => c.q - z)
  have hB : B.card = (c.Sl (i + 2)).card := card_image_of_injective _ (fun a b h => by simpa using h)
  have key := mem_iff_of_fill (A := A) (B := B) (I := Icc 0 c.q)
    (by intro y hy; simp only [A, Sl, mem_filter, mem_Icc] at hy ⊢
        exact ⟨(c.sub _ y hy.1).1, hy.2⟩)
    (by intro y hy; simp only [B, Sl, mem_image, mem_filter, mem_Icc] at hy ⊢
        obtain ⟨z, ⟨hz, hzq⟩, rfl⟩ := hy; have := (c.sub _ z hz).1; omega)
    (by rw [disjoint_left]; intro y hy hy'
        simp only [A, B, Sl, mem_image, mem_filter] at hy hy'
        obtain ⟨z, ⟨hz, _⟩, hzy⟩ := hy'
        exact c.avoid' i (c.zero_mem i) hy.1 hz (by rw [show 0 + y + z - c.q = 0 by omega]; simp))
    (by rw [hB, Int.card_Icc]; unfold sig qp at h0; simp only [A]; omega)
    x (by simp only [mem_Icc]; omega)
  simp only [A, B, Sl, mem_filter, mem_image] at key
  constructor
  · intro hxs hz; exact (key.1 ⟨hxs, hxq⟩) ⟨c.q - x, ⟨hz, by omega⟩, by ring⟩
  · intro hz
    refine (key.2 ?_).1
    rintro ⟨z, ⟨hz', _⟩, hzx⟩
    exact hz (by rw [show c.q - x = z by omega]; exact hz')

/-- `d_i = 0`: in the middle, side `i+1` is the reflected complement of side `i+2` about
`p + q − L_i`. -/
theorem dd_zero_iff (hN : c.Cut N) (i : Fin 3) (h0 : c.dd N i = 0) (x : ℤ)
    (hx : x ∈ c.Imid N (i + 1)) : x ∈ c.S (i + 1) ↔ p + c.q - c.L i - x ∉ c.S (i + 2) := by
  classical
  have hm1 : c.m (i + 1) = c.q' - c.L (i + 1) := rfl
  have hm2 : c.m (i + 2) = c.q' - c.L (i + 2) := rfl
  have hq' : c.q' = c.L i + c.L (i + 1) + c.L (i + 2) - p - c.q := by
    unfold q' P; fin_cases i <;> simp <;> ring
  set A := (c.S (i + 1)).filter (· ∈ c.Imid N (i + 1))
  set B := ((c.S (i + 2)).filter (· ∈ c.Imid N (i + 2))).image (fun z => p + c.q - c.L i - z)
  have hB : B.card = ((c.S (i + 2)).filter (· ∈ c.Imid N (i + 2))).card :=
    card_image_of_injective _ (fun a b h => by simpa using h)
  have key := mem_iff_of_fill (A := A) (B := B) (I := c.Imid N (i + 1))
    (by intro y hy; exact (mem_filter.1 hy).2)
    (by intro y hy; simp only [B, mem_image, mem_filter] at hy
        obtain ⟨z, ⟨_, hz⟩, rfl⟩ := hy
        simp only [Imid, mem_Icc] at hz ⊢; rw [hm1]; rw [hm2] at hz; constructor <;> omega)
    (by rw [disjoint_left]; intro y hy hy'
        simp only [A, B, mem_filter, mem_image] at hy hy'
        obtain ⟨z, ⟨hz, _⟩, rfl⟩ := hy'
        exact c.avoid' i (c.L_mem i) hy.1 hz
          (by rw [show c.L i + (↑p + c.q - c.L i - z) + z - c.q = p by ring]))
    (by unfold dd at h0; simp only [A]; omega)
    x hx
  simp only [A, B, mem_filter, mem_image] at key
  have hzI : p + c.q - c.L i - x ∈ c.Imid N (i + 2) := by
    simp only [Imid, mem_Icc] at hx ⊢; rw [hm2]; rw [hm1] at hx; constructor <;> omega
  constructor
  · intro hxs hz; exact (key.1 ⟨hxs, hx⟩) ⟨_, ⟨hz, hzI⟩, by ring⟩
  · intro hz
    refine (key.2 ?_).1
    rintro ⟨z, ⟨hz', _⟩, hzx⟩
    exact hz (by rw [show p + c.q - c.L i - x = z by omega]; exact hz')

/-- Index of a multiple in the low part after `q`. -/
theorem mult_index (hh : 0 < h) (hN : c.Cut N) (i : Fin 3) (x : ℤ) (hx1 : c.qp ≤ x)
    (hx2 : x ≤ N - c.m i) (hdvd : h ∣ c.m i + x) :
    (c.m i + x) / h ∈ Icc (c.uu h i + 1) (N / h) ∧ h * ((c.m i + x) / h) - c.m i = x := by
  obtain ⟨t, ht⟩ := hdvd
  have hmq := m_add_qp (c := c) i
  have hdo : c.D i + c.aa = h * c.uu h i + c.oo h i := (Int.mul_ediv_add_emod _ _).symm
  have ho1 : c.oo h i < h := Int.emod_lt_of_pos _ hh
  have ho0 : 0 ≤ c.oo h i := Int.emod_nonneg _ hh.ne'
  have htd : (c.m i + x) / h = t := by rw [ht]; exact Int.mul_ediv_cancel_left _ hh.ne'
  rw [htd]
  refine ⟨mem_Icc.2 ⟨?_, ?_⟩, by linarith⟩
  · by_contra hlt; push Not at hlt
    have : h * t ≤ h * c.uu h i := mul_le_mul_of_nonneg_left (by omega) hh.le
    omega
  · have hB' : N < h * (N / h + 1) := by
      have := Int.lt_mul_ediv_self_add (x := N) hh; linarith
    by_contra hlt; push Not at hlt
    have : h * (N / h + 1) ≤ h * t := mul_le_mul_of_nonneg_left (by omega) hh.le
    omega

/-- Low part after `q` at divisor `h` with `F_i = ∅`, `b_i = 0`: `x ∈ S_i ↔ h ∤ m_i + x`. -/
theorem low_iff (hh : 0 < h) (hN : c.Cut N) (i : Fin 3) (hF : c.Fm N h i = ∅) (hb : c.bb N h i = 0)
    (x : ℤ) (hx1 : c.qp ≤ x) (hx2 : x ≤ N - c.m i) : x ∈ c.S i ↔ ¬ h ∣ c.m i + x := by
  constructor
  · intro hx hd
    obtain ⟨hI, he⟩ := mult_index hh hN i x hx1 hx2 hd
    have : (c.m i + x) / h ∈ c.Fm N h i := by
      simp only [Fm, mem_filter]; exact ⟨hI, by rw [he]; exact hx⟩
    rw [hF] at this; simp at this
  · intro hnd
    by_contra hx
    have : x ∈ (Icc c.qp (N - c.m i)).filter (fun x => x ∉ c.S i ∧ ¬ h ∣ c.m i + x) := by
      simp only [mem_filter, mem_Icc]; exact ⟨⟨hx1, hx2⟩, hx, hnd⟩
    have hpos := card_pos.2 ⟨x, this⟩
    unfold bb at hb; omega

/-- High part at divisor `h` with `C_i = ∅`: `x ∈ S_i ↔ h ∣ L_i − x` for `L_i − N ≤ x ≤ L_i`. -/
theorem high_iff (hh : 0 < h) (hdiv : c.DivCut N h) (i : Fin 3) (hC : c.Cm N h i = ∅) (x : ℤ)
    (hx1 : c.L i - N ≤ x) (hx2 : x ≤ c.L i) : x ∈ c.S i ↔ h ∣ c.L i - x := by
  constructor
  · intro hx; apply hdiv i
    simp only [defic, mem_filter, mem_image]; exact ⟨⟨x, hx, rfl⟩, by omega, by omega⟩
  · rintro ⟨t, ht⟩
    by_contra hx
    have hN0 : 0 ≤ t := by
      rcases lt_or_ge t 0 with h' | h'
      · nlinarith
      · exact h'
    have htB : t ≤ N / h := (Int.le_ediv_iff_mul_le hh).2 (by nlinarith)
    have : t ∈ c.Cm N h i := by
      simp only [Cm, mem_filter, mem_Icc, defic, mem_image]
      refine ⟨⟨hN0, htB⟩, ?_⟩
      rintro ⟨⟨y, hy, hyv⟩, -⟩
      exact hx (by rw [show x = y by omega]; exact hy)
    rw [hC] at this; simp at this

/-- **The two sides coincide** (DENSEFOUR l.55). -/
theorem sides_equal (hh : 0 < h) (hN : c.Cut N) (hdiv : c.DivCut N h)
    (hC : ∀ i, c.Cm N h i = ∅) (hF : ∀ i, c.Fm N h i = ∅) (hb : ∀ i, c.bb N h i = 0)
    (i : Fin 3) (hD : c.D (i + 1) = c.D (i + 2)) (hg1 : c.gg N (i + 1) = 0)
    (hg2 : c.gg N (i + 2) = 0) : c.S (i + 1) = c.S (i + 2) := by
  have hL : c.L (i + 1) = c.L (i + 2) := by unfold D at hD; omega
  have hm : c.m (i + 1) = c.m (i + 2) := by unfold m; rw [hL]
  have s1 := sig_nonneg (c := c) (i + 1); have d1 := dd_nonneg hN (i + 1)
  have s2 := sig_nonneg (c := c) (i + 2); have d2 := dd_nonneg hN (i + 2)
  unfold gg at hg1 hg2
  have hs1 : c.sig (i + 1) = 0 := by omega
  have hs2 : c.sig (i + 2) = 0 := by omega
  have hd1 : c.dd N (i + 1) = 0 := by omega
  have hd2 : c.dd N (i + 2) = 0 := by omega
  have e11 := fin3_11 i; have e12 := fin3_12 i; have e21 := fin3_21 i; have e22 := fin3_22 i
  have hLi := hN.hL (i + 1)
  have hQ := hN.hQ
  have hq' : c.q' = c.L i + c.L (i + 1) + c.L (i + 2) - p - c.q := by
    unfold q' P; fin_cases i <;> simp <;> ring
  ext x
  by_cases hxr : x < 0 ∨ c.L (i + 1) < x
  · constructor
    · intro hx; have := c.sub _ x hx; omega
    · intro hx; have := c.sub _ x hx; omega
  push Not at hxr
  obtain ⟨hx0, hxL⟩ := hxr
  by_cases hxq : x ≤ c.q
  · -- through `q`
    have hq0 : 0 ≤ c.q := le_trans hx0 hxq
    have k2 := sig_zero_iff hq0 (i + 2) hs2 (c.q - x) (by omega) (by omega)
    have k1 := sig_zero_iff hq0 (i + 1) hs1 x hx0 hxq
    rw [e21, e22] at k2; rw [e11, e12] at k1
    rw [show c.q - (c.q - x) = x by ring] at k2
    rw [k1]; constructor
    · intro h1 h2; exact (k2.1 h2) h1
    · intro h1; by_contra h2; exact h1 ((k2.2 h2))
  · push Not at hxq
    have hqp : c.qp ≤ x := by unfold qp; omega
    by_cases hxlow : x ≤ N - c.m (i + 1)
    · rw [low_iff hh hN (i + 1) (hF _) (hb _) x hqp hxlow,
        low_iff hh hN (i + 2) (hF _) (hb _) x hqp (by rw [← hm]; exact hxlow), hm]
    · push Not at hxlow
      by_cases hxhi : c.L (i + 1) - N ≤ x
      · rw [high_iff hh hdiv (i + 1) (hC _) x hxhi hxL,
          high_iff hh hdiv (i + 2) (hC _) x (by rw [← hL]; exact hxhi) (by rw [← hL]; exact hxL), hL]
      · push Not at hxhi
        -- middle: both are reflected complements of `S_i`
        have hxI1 : x ∈ c.Imid N (i + 1) := by simp only [Imid, mem_Icc]; constructor <;> omega
        have hxI2 : x ∈ c.Imid N (i + 2) := by
          simp only [Imid, mem_Icc]; rw [← hm, ← hL]; constructor <;> omega
        set y := p + c.q - c.L (i + 2) - x
        have hmi : c.m i = c.q' - c.L i := rfl
        have hm1 : c.m (i + 1) = c.q' - c.L (i + 1) := rfl
        have hyI : y ∈ c.Imid N i := by
          simp only [Imid, mem_Icc] at hxI1 ⊢; rw [hmi]; rw [hm1] at hxI1; constructor <;> omega
        have k1 := dd_zero_iff hN (i + 1) hd1 x (by rw [e11]; exact hxI2)
        have k2 := dd_zero_iff hN (i + 2) hd2 y (by rw [e21]; exact hyI)
        rw [e11, e12] at k1; rw [e21, e22] at k2
        rw [show p + c.q - c.L (i + 2) - y = x by simp only [y]; ring] at k2
        rw [k1, hL]
        constructor
        · intro hx hy; exact (k2.1 hy) hx
        · intro hy; by_contra hx; exact hy (k2.2 hx)

end LiftCfg

end BridgePlan.HalfA

-- ===== DenseFour =====

/-!
# DENSEFOUR (DENSEFOUR l.13–17): no common divisor `h ≥ 4` of the deficits through a cut

For a lifted extremal failure (`r ≥ 10`) and a cut `N` (`Cut`), no `h ≥ 4` divides every upper deficit
`≤ N` on all three sides. Inputs: LASTHOLE in lifted form (`LastHoleLiftStmt`, a named hypothesis: the
two sides opposite a side of maximal size have at least three colliding sums; this is block B2's
`loss_ge_three` read in a lifted frame) and the corrections of the admissibility condition.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfA

open LowDensity

/-- LASTHOLE in lifted coordinates (LARGEPRIMES l.161–164, 183–191; LASTHOLE): opposite a side
of maximal size, at least three integer sums of the other two sides collide modulo `p`. -/
def LastHoleLiftStmt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)) (c : LiftCfg p), Extremal A B C →
    c.IsLiftOf (side A B C) → 10 ≤ trioR A B C → ∀ i, (∀ j, c.sz j ≤ c.sz i) →
      3 ≤ ((c.S (i + 1) + c.S (i + 2)).filter (fun s => s + (p : ℤ) ∈ c.S (i + 1) + c.S (i + 2))).card

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N h : ℤ}

/-- Three collisions give `u_i ≥ 2` (DENSEFOUR l.45). -/
theorem uu_ge_two (hh : 0 < h) (hN : c.Cut N) (hdiv : c.DivCut N h) (i : Fin 3)
    (h3 : 3 ≤ ((c.S (i + 1) + c.S (i + 2)).filter (fun s => s + (p : ℤ) ∈ c.S (i + 1) + c.S (i + 2))).card) :
    2 ≤ c.uu h i := by
  classical
  have hDi := c.D_eq i
  have hDN := hN.hD i
  have ha := aa_nonneg (c := c)
  have hD0 := hN.hDnn i
  set T := (c.S (i + 1) + c.S (i + 2)).filter (fun s => s + (p : ℤ) ∈ c.S (i + 1) + c.S (i + 2))
  have hmap : ∀ s ∈ T, c.D i - s ∈ (Icc 0 (c.D i)).filter (h ∣ ·) := by
    intro s hs
    simp only [T, mem_filter, Finset.mem_add] at hs
    obtain ⟨⟨y, hy, z, hz, rfl⟩, ⟨y', hy', z', hz', hyz⟩⟩ := hs
    have := c.sub _ y hy; have := c.sub _ z hz; have := c.sub _ y' hy'; have := c.sub _ z' hz'
    have d1 : h ∣ c.L (i + 1) - y' := hdiv _ _ (by
      simp only [defic, mem_filter, mem_image]; exact ⟨⟨y', hy', rfl⟩, by omega, by omega⟩)
    have d2 : h ∣ c.L (i + 2) - z' := hdiv _ _ (by
      simp only [defic, mem_filter, mem_image]; exact ⟨⟨z', hz', rfl⟩, by omega, by omega⟩)
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [show c.D i - (y + z) = (c.L (i + 1) - y') + (c.L (i + 2) - z') by omega]
    exact dvd_add d1 d2
  have c1 : T.card ≤ ((Icc 0 (c.D i)).filter (h ∣ ·)).card :=
    card_le_card_of_injOn (fun s => c.D i - s) (fun s hs => hmap s hs)
      (fun a _ b _ hab => by simp only at hab; omega)
  have c2 : ((Icc 0 (c.D i)).filter (h ∣ ·)).card ≤ (Icc 0 (c.D i / h)).card := by
    apply card_le_card_of_injOn (fun v => v / h)
    · intro v hv
      simp only [mem_Icc, coe_filter, Set.mem_ofPred_eq] at hv
      simp only [coe_Icc, Set.mem_Icc]
      exact ⟨Int.ediv_nonneg hv.1.1 hh.le, Int.ediv_le_ediv hh hv.1.2⟩
    · intro a ha' b hb' hab
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at ha' hb'
      obtain ⟨ka, rfl⟩ := ha'.2; obtain ⟨kb, rfl⟩ := hb'.2
      simp only [Int.mul_ediv_cancel_left _ hh.ne'] at hab; rw [hab]
  rw [Int.card_Icc] at c2
  have : 2 ≤ c.D i / h := by omega
  exact le_trans this (Int.ediv_le_ediv hh (by omega))

end LiftCfg

theorem side_ge {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)} (h : Admissible A B C) (i : Fin 3) :
    ((side A B C i).card : ℤ) ≥ trioR A B C + 3 +
      delta (trioR A B C) (side A B C i) (side A B C (i + 1)) (side A B C (i + 2)) := by
  obtain ⟨-, -, -, -, h1, h2, h3⟩ := h
  fin_cases i
  · exact h1
  · simp only [side]; show _ ≥ _ + delta _ B C A; rw [delta_swap]; exact h2
  · exact h3

/-- **DENSEFOUR** (DENSEFOUR l.13–17). -/
theorem densefour (hLH : LastHoleLiftStmt) {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}
    (hE : Extremal A B C) (c : LiftCfg p) (hc : c.IsLiftOf (side A B C)) (hr : 10 ≤ trioR A B C)
    (N h : ℤ) (hN : c.Cut N) (hh : 4 ≤ h) (hdiv : c.DivCut N h) : False := by
  have hh0 : 0 < h := by omega
  have hrr := c.r_of_lift hc
  have hge := c.size_ge_of_lift hE hc
  have hp2 : p ≠ 2 := by
    intro hp2
    have h0 := hge 0; have h1 := hge 1; have h2 := hge 2
    unfold LiftCfg.r LiftCfg.sz at h0 h1 h2 hrr
    subst hp2; omega
  have hpodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  obtain ⟨kp, hkp⟩ := hpodd
  have hS : c.SizeHyp h := {
    e_nonneg := fun i => by have := hge i; unfold LiftCfg.ee; omega
    e_even := by
      refine ⟨(p - 4 * c.r - 9 : ℤ) / 2, ?_⟩
      unfold LiftCfg.ee LiftCfg.r LiftCfg.sz at *
      omega
    D_odd := by
      refine ⟨c.L 0 + c.L 1 + c.L 2 - 3 * kp - 2, ?_⟩
      unfold LiftCfg.D LiftCfg.P; push_cast [hkp]; ring
    lasthole := fun i hi => LiftCfg.uu_ge_two hh0 hN hdiv i (hLH p A B C c hE hc hr i hi) }
  obtain ⟨h4, hz⟩ := LiftCfg.h_eq_four hh hN hdiv hS
  subst h4
  obtain ⟨hC, hF, hb⟩ := LiftCfg.four_empty hN hdiv hS hz
  obtain ⟨i, hD, hg1, hg2, he⟩ := LiftCfg.four_cases hN hdiv hS hz
  have hsame := LiftCfg.sides_equal hh0 hN hdiv hC hF hb i hD hg1 hg2
  -- the two sides `i+1`, `i+2` are translates
  have hc' := hc
  obtain ⟨d, hd, t, hX, -⟩ := hc
  have htr : IsTranslate (side A B C (i + 1)) (side A B C (i + 2)) := by
    refine ⟨t (i + 1) - t (i + 2), ?_⟩
    rw [hX (i + 1), hX (i + 2), hsame, image_image]
    congr 1; funext z; simp only [Function.comp]; ring
  have hcard : ∀ j, ((side A B C j).card : ℤ) = c.sz j := fun j => by
    rw [c.card_of_lift hc' j]; rfl
  have hadm := hE.bad.1
  rcases he with ⟨e1, e2⟩ | ⟨e0, e1, e2⟩
  · have hs := side_ge hadm (i + 1)
    have hdel : delta (trioR A B C) (side A B C (i + 1)) (side A B C (i + 1 + 1))
        (side A B C (i + 1 + 2)) = 1 := by
      unfold delta; split_ifs with hcond
      · rfl
      · exfalso; apply hcond; left; refine ⟨by omega, Or.inl ?_⟩
        rw [LiftCfg.fin3_11]; exact htr
    rw [hdel, hcard] at hs; unfold LiftCfg.ee at e1; omega
  · have hs := side_ge hadm i
    have hdel : delta (trioR A B C) (side A B C i) (side A B C (i + 1)) (side A B C (i + 2)) = 1 := by
      unfold delta; split_ifs with hcond
      · rfl
      · exfalso; apply hcond; right
        refine ⟨by omega, htr, ?_, ?_⟩
        · rw [hcard]; unfold LiftCfg.ee at e1; omega
        · rw [hcard]; unfold LiftCfg.ee at e2; omega
    rw [hdel, hcard] at hs; unfold LiftCfg.ee at e0; omega

end BridgePlan.HalfA

-- ===== LossGlue =====

/-!
# LASTHOLE in the lifted frame, from block B2's `loss_ge_three` (2.3)

The lift `S_j ↦ δ S_j + τ_j` (`δ, τ_j` integer representatives of `d, t_j`) is an integer lift of the
side `j`; its sumset is an injective image of `S_j + S_k`, and the side sumset is an injective image of
the residues of `S_j + S_k`. So the projection loss is `|T| − |T mod p|` with `T = S_j + S_k ⊆ [0, 2p)`,
which is the number of `s ∈ T` with `s + p ∈ T`.
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfA

open LowDensity

/-- Block B2's statement `loss_ge_three` (2.3), as a `Prop`. -/
def LossGeThreeStmt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B C : Finset (ZMod p)), Extremal A B C → A.card ≤ B.card →
    B.card ≤ C.card → 10 ≤ trioR A B C → ∀ U' V' : Finset ℤ, IsLift U' A → IsLift V' B →
      3 ≤ loss U' V' A B

variable {p : ℕ} [Fact p.Prime]

/-- `|T| − |T mod p| = #{s ∈ T : s + p ∈ T}` for `T ⊆ [0, 2p)`. -/
theorem card_sub_card_cast (T : Finset ℤ) (hT : ∀ s ∈ T, 0 ≤ s ∧ s < 2 * p) :
    (T.card : ℤ) - (T.image (fun s : ℤ => (s : ZMod p))).card =
      (T.filter (fun s => s + (p : ℤ) ∈ T)).card := by
  classical
  set T2 := T.filter (fun s => s - (p : ℤ) ∈ T)
  have himg : T.image (fun s : ℤ => (s : ZMod p)) = (T \ T2).image (fun s : ℤ => (s : ZMod p)) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hx
      by_cases h2 : s ∈ T2
      · have hs' : s - p ∈ T := (mem_filter.1 h2).2
        refine mem_image.2 ⟨s - p, mem_sdiff.2 ⟨hs', fun h3 => ?_⟩, by simp⟩
        have := (hT _ (mem_filter.1 h3).2).1; have := (hT s hs).2; omega
      · exact mem_image.2 ⟨s, mem_sdiff.2 ⟨hs, h2⟩, rfl⟩
    · exact image_subset_image sdiff_subset
  have hinj : Set.InjOn (fun s : ℤ => (s : ZMod p)) (T \ T2 : Finset ℤ) := by
    intro a ha b hb hab
    simp only [coe_sdiff, Set.mem_diff, mem_coe] at ha hb
    simp only at hab
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hab
    obtain ⟨k, hk⟩ := hab
    have ha' := hT a ha.1; have hb' := hT b hb.1
    have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have hk1 : k = -1 ∨ k = 0 ∨ k = 1 := by
      have h1 : -2 < k := by nlinarith
      have h2 : k < 2 := by nlinarith
      omega
    rcases hk1 with rfl | rfl | rfl
    · exfalso; apply ha.2; simp only [T2, mem_filter]; exact ⟨ha.1, by rw [show a - p = b by linarith]; exact hb.1⟩
    · linarith
    · exfalso; apply hb.2; simp only [T2, mem_filter]; exact ⟨hb.1, by rw [show b - p = a by linarith]; exact ha.1⟩
  have hc1 : (T.image (fun s : ℤ => (s : ZMod p))).card = (T \ T2).card := by
    rw [himg, card_image_of_injOn hinj]
  have hc2 : (T \ T2).card + T2.card = T.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have hc3 : T2.card = (T.filter (fun s => s + (p : ℤ) ∈ T)).card := by
    apply card_bij (fun (s : ℤ) _ => s - (p : ℤ))
    · intro s hs; simp only [T2, mem_filter] at hs ⊢; exact ⟨hs.2, by simpa using hs.1⟩
    · intro a _ b _ h; simpa using h
    · intro s hs; simp only [T2, mem_filter] at hs ⊢
      exact ⟨s + p, ⟨hs.2, by simpa using hs.1⟩, by ring⟩
  omega

/-- The integer lift `δ S + τ` of the side `d S + t`. -/
theorem lift_of_side (S : Finset ℤ) (L : ℤ) (hS : ∀ x ∈ S, 0 ≤ x ∧ x ≤ L) (hL : L < p)
    (d t : ZMod p) (hd : d ≠ 0) :
    IsLift (S.image (fun z => ((d.val : ℤ)) * z + (t.val : ℤ)))
      (S.image (fun z : ℤ => d * (z : ZMod p) + t)) := by
  have hdv : (d.val : ℤ) ≠ 0 := by exact_mod_cast (ZMod.val_ne_zero d).2 hd
  have hinj : Set.InjOn (fun z : ℤ => d * (z : ZMod p) + t) S := by
    intro z hz z' hz' h
    simp only at h
    have h1 : (z : ZMod p) = z' := mul_left_cancel₀ hd (add_right_cancel h)
    rw [ZMod.intCast_eq_intCast_iff'] at h1
    have := hS z hz; have := hS z' hz'
    rwa [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h1
  refine ⟨?_, ?_⟩
  · rw [image_image]; apply image_congr; intro z _
    simp
  · rw [card_image_of_injective _ (fun a b h => by
      have h' : (d.val : ℤ) * a + t.val = (d.val : ℤ) * b + t.val := h
      exact mul_left_cancel₀ hdv (by linarith)), card_image_of_injOn hinj]

/-- The loss of the lifts `δ S_j + τ_j`, `δ S_k + τ_k` counts the collisions of `S_j + S_k`. -/
theorem loss_lift_eq (Sj Sk : Finset ℤ) (Lj Lk : ℤ) (hSj : ∀ x ∈ Sj, 0 ≤ x ∧ x ≤ Lj)
    (hSk : ∀ x ∈ Sk, 0 ≤ x ∧ x ≤ Lk) (hLj : Lj < p) (hLk : Lk < p) (d tj tk : ZMod p) (hd : d ≠ 0) :
    loss (Sj.image (fun z => ((d.val : ℤ)) * z + (tj.val : ℤ)))
      (Sk.image (fun z => ((d.val : ℤ)) * z + (tk.val : ℤ)))
      (Sj.image (fun z : ℤ => d * (z : ZMod p) + tj)) (Sk.image (fun z : ℤ => d * (z : ZMod p) + tk))
      = ((Sj + Sk).filter (fun s => s + (p : ℤ) ∈ Sj + Sk)).card := by
  classical
  have hdv : (d.val : ℤ) ≠ 0 := by exact_mod_cast (ZMod.val_ne_zero d).2 hd
  have e1 : Sj.image (fun z => ((d.val : ℤ)) * z + (tj.val : ℤ)) +
      Sk.image (fun z => ((d.val : ℤ)) * z + (tk.val : ℤ)) =
      (Sj + Sk).image (fun s => (d.val : ℤ) * s + ((tj.val : ℤ) + tk.val)) := by
    ext x; simp only [mem_add, mem_image]; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨y + z, ⟨y, hy, z, hz, rfl⟩, by ring⟩
    · rintro ⟨s, ⟨y, hy, z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, by ring⟩
  have e2 : Sj.image (fun z : ℤ => d * (z : ZMod p) + tj) + Sk.image (fun z : ℤ => d * (z : ZMod p) + tk)
      = ((Sj + Sk).image (fun s : ℤ => (s : ZMod p))).image (fun x => d * x + (tj + tk)) := by
    rw [image_image]
    ext x; simp only [mem_add, mem_image, Function.comp]; constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨y + z, ⟨y, hy, z, hz, rfl⟩, by push_cast; ring⟩
    · rintro ⟨s, ⟨y, hy, z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, by push_cast; ring⟩
  have hT : ∀ s ∈ Sj + Sk, 0 ≤ s ∧ s < 2 * p := by
    intro s hs; obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.1 hs
    have := hSj y hy; have := hSk z hz; omega
  have key := card_sub_card_cast (Sj + Sk) hT
  unfold loss
  rw [e1, e2, card_image_of_injective _ (fun a b h => by
      have h' : (d.val : ℤ) * a + (tj.val + tk.val) = (d.val : ℤ) * b + (tj.val + tk.val) := h
      exact mul_left_cancel₀ hdv (by linarith)),
    card_image_of_injective _ (fun a b h => mul_left_cancel₀ hd (add_right_cancel h))]
  exact key

/-- `LastHoleLiftStmt` from block B2's `loss_ge_three`. -/
theorem lastHoleLift_proved (hL3 : LossGeThreeStmt) : LastHoleLiftStmt := by
  intro p _ A B C c hE hc hr i hi
  obtain ⟨d, hd, t, hX, hq⟩ := hc
  have hc' : c.IsLiftOf (side A B C) := ⟨d, hd, t, hX, hq⟩
  -- the trio `(side (i+1), side (i+2), side i)` is extremal
  have hE' : Extremal (side A B C (i + 1)) (side A B C (i + 2)) (side A B C i) := by
    fin_cases i
    · simpa [side] using extremal_rot hE
    · simpa [side] using extremal_rot (extremal_rot hE)
    · simpa [side] using hE
  have hr' : trioR (side A B C (i + 1)) (side A B C (i + 2)) (side A B C i) = trioR A B C := by
    unfold trioR; fin_cases i <;> simp [side] <;> ring
  have hcard : ∀ j, (side A B C j).card = (c.S j).card := c.card_of_lift hc'
  have hmax1 : (side A B C (i + 1)).card ≤ (side A B C i).card := by
    rw [hcard, hcard]; have := hi (i + 1); unfold LiftCfg.sz at this; omega
  have hmax2 : (side A B C (i + 2)).card ≤ (side A B C i).card := by
    rw [hcard, hcard]; have := hi (i + 2); unfold LiftCfg.sz at this; omega
  set Uj := (c.S (i + 1)).image (fun z => ((d.val : ℤ)) * z + ((t (i + 1)).val : ℤ))
  set Uk := (c.S (i + 2)).image (fun z => ((d.val : ℤ)) * z + ((t (i + 2)).val : ℤ))
  have hUj : IsLift Uj (side A B C (i + 1)) := by
    rw [hX (i + 1)]; exact lift_of_side _ _ (c.sub _) (c.L_lt _) d _ hd
  have hUk : IsLift Uk (side A B C (i + 2)) := by
    rw [hX (i + 2)]; exact lift_of_side _ _ (c.sub _) (c.L_lt _) d _ hd
  have hloss : loss Uj Uk (side A B C (i + 1)) (side A B C (i + 2)) =
      ((c.S (i + 1) + c.S (i + 2)).filter (fun s => s + (p : ℤ) ∈ c.S (i + 1) + c.S (i + 2))).card := by
    rw [hX (i + 1), hX (i + 2)]
    exact loss_lift_eq _ _ _ _ (c.sub _) (c.sub _) (c.L_lt _) (c.L_lt _) d _ _ hd
  rcases le_total (side A B C (i + 1)).card (side A B C (i + 2)).card with h12 | h21
  · have := hL3 p _ _ _ hE' h12 hmax2 (by rw [hr']; exact hr) Uj Uk hUj hUk
    rw [hloss] at this; exact_mod_cast this
  · have := hL3 p _ _ _ (extremal_swap12 hE') h21 hmax1
      (by rw [trioR_swap12, hr']; exact hr) Uk Uj hUk hUj
    have hsym : loss Uk Uj (side A B C (i + 2)) (side A B C (i + 1)) =
        loss Uj Uk (side A B C (i + 1)) (side A B C (i + 2)) := by
      unfold loss; rw [add_comm Uk, add_comm (side A B C (i + 2))]
    rw [hsym, hloss] at this; exact_mod_cast this

/-- **DENSEFOUR** with LASTHOLE supplied by block B2's statement. -/
theorem densefour' (hL3 : LossGeThreeStmt) {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}
    (hE : Extremal A B C) (c : LiftCfg p) (hc : c.IsLiftOf (side A B C)) (hr : 10 ≤ trioR A B C)
    (N h : ℤ) (hN : c.Cut N) (hh : 4 ≤ h) (hdiv : c.DivCut N h) : False :=
  densefour (lastHoleLift_proved hL3) hE c hc hr N h hN hh hdiv

end BridgePlan.HalfA

-- ===== DenseThree =====

/-!
# DENSEFOUR, the claim at divisor three (DENSEFOUR l.57–75)

If every upper deficit through the cut is a multiple of three, all `F_i` are empty, i.e. every low
point `x` of side `i` with `(q+1)₊ ≤ x ≤ N − m_i` has `m_i + x ≢ 0 (mod 3)` (`dense_three_low`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfA

namespace LiftCfg

variable {p : ℕ} {c : LiftCfg p} {N h : ℤ}

/-- `v_i = g_{i+1} + g_{i+2} + e_i + o_i`. -/
def vv (c : LiftCfg p) (N h : ℤ) (i : Fin 3) : ℤ := c.gg N (i + 1) + c.gg N (i + 2) + c.ee i + c.oo h i

/-- Integer Cauchy–Davenport for differences. -/
theorem card_sub_ge (A B : Finset ℤ) (hA : A.Nonempty) (hB : B.Nonempty) :
    (A.card : ℤ) + B.card - 1 ≤ (A + B.image (fun b => -b)).card := by
  have hB' : (B.image (fun b => -b)).Nonempty := hB.image _
  have := cauchy_davenport_add_of_linearOrder_isCancelAdd hA hB'
  rw [card_image_of_injective _ neg_injective] at this
  have h1 : 1 ≤ A.card := card_pos.2 hA
  omega

theorem sum3 (f : Fin 3 → ℤ) (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    f X + f Y + f Z = f 0 + f 1 + f 2 := by
  fin_cases X <;> fin_cases Y <;> fin_cases Z <;> simp at hXY hXZ hYZ ⊢ <;> ring

theorem two_cases (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (j = i + 1 ∧ k = i + 2) ∨ (j = i + 2 ∧ k = i + 1) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk ⊢

theorem avoid_any (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x y z : ℤ}
    (hx : x ∈ c.S i) (hy : y ∈ c.S j) (hz : z ∈ c.S k) : ¬ ((p : ℤ) ∣ x + y + z - c.q) := by
  rcases two_cases i j k hij hik hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact c.avoid' i hx hy hz
  · have := c.avoid' i hx hz hy
    rwa [show x + z + y - c.q = x + y + z - c.q by ring] at this

/-- Elements of `F_i` are not sums of a deficit of side `j` and one of side `k` (`{i,j,k}` all). -/
theorem Fm_no_rep (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {x : ℤ} (hx : x ∈ c.Fm N h i) {s t : ℤ} (hs : s ∈ c.defic j 0 N) (ht : t ∈ c.defic k 0 N)
    (hst : s + t = h * x) : False := by
  simp only [defic, mem_filter, mem_image] at hs ht
  obtain ⟨⟨y, hy, rfl⟩, -⟩ := hs
  obtain ⟨⟨z, hz, rfl⟩, -⟩ := ht
  have hxS : h * x - c.m i ∈ c.S i := (mem_filter.1 hx).2
  have hmi : c.m i = c.q' - c.L i := rfl
  have hq' : c.q' = c.L 0 + c.L 1 + c.L 2 - p - c.q := rfl
  have hL := sum3 c.L i j k hij hik hjk
  exact avoid_any i j k hij hik hjk hxS hy hz
    (by rw [show h * x - c.m i + y + z - c.q = p by omega])

theorem Fm_sub_Cm_any (hh : 0 < h) (hN : c.Cut N) (i j : Fin 3) (hij : i ≠ j) :
    c.Fm N h i ⊆ c.Cm N h j := by
  have := Fm_sub_Cm (c := c) hh hN i
  have h1 := fin3_ne1 i; have h2 := fin3_ne2 i
  fin_cases i <;> fin_cases j <;> simp at hij <;> simp_all

theorem Fm_range (i : Fin 3) {x : ℤ} (hx : x ∈ c.Fm N h i) : c.uu h i + 1 ≤ x ∧ x ≤ N / h := by
  simp only [Fm, mem_filter, mem_Icc] at hx; exact hx.1

theorem vv_nonneg (hN : c.Cut N) (hS : c.SizeHyp h) (hh : 0 < h) (i : Fin 3) : 0 ≤ c.vv N h i := by
  have := gg_nonneg hN (i + 1); have := gg_nonneg hN (i + 2); have := hS.e_nonneg i
  have := oo_nonneg (c := c) hh i; unfold vv; omega

theorem vv_sum (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z) :
    c.vv N h X + c.vv N h Y + c.vv N h Z = 2 * (c.gg N 0 + c.gg N 1 + c.gg N 2) +
      (c.ee 0 + c.ee 1 + c.ee 2) + (c.oo h 0 + c.oo h 1 + c.oo h 2) := by
  rw [sum3 (c.vv N h) X Y Z hXY hXZ hYZ]; unfold vv; simp; ring

/-- Budget at divisor three in the form (3) of DENSEFOUR (l.62). -/
theorem budget3 (hN : c.Cut N) (hdiv : c.DivCut N 3) (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z)
    (hYZ : Y ≠ Z) : 2 * c.uu 3 X = 3 * (c.zz N 3 0 + c.zz N 3 1 + c.zz N 3 2) - c.zz N 3 X +
      c.vv N 3 Y + c.vv N 3 Z - 2 + 2 * c.aa := by
  have h3 : (0 : ℤ) < 3 := by norm_num
  have hb := budget h3 hN hdiv X
  have hs := budget_sum h3 hN hdiv
  have hv := vv_sum (c := c) (N := N) (h := 3) X Y Z hXY hXZ hYZ
  unfold vv at hv ⊢
  linarith

theorem zz_pair_nonneg (hh : 0 < h) (hN : c.Cut N) (Y Z : Fin 3) (hYZ : Y ≠ Z) :
    0 ≤ c.zz N h Y + c.zz N h Z := by
  have f1 := card_le_card (Fm_sub_Cm_any hh hN Y Z hYZ)
  have f2 := card_le_card (Fm_sub_Cm_any hh hN Z Y hYZ.symm)
  have b1 : 0 ≤ c.bb N h Y := Int.natCast_nonneg _
  have b2 : 0 ≤ c.bb N h Z := Int.natCast_nonneg _
  unfold zz; omega

theorem zero_mem_defic (hN : c.Cut N) (i : Fin 3) : (0 : ℤ) ∈ c.defic i 0 N := by
  simp only [defic, mem_filter, mem_image]
  exact ⟨⟨_, c.L_mem i, by ring⟩, le_refl _, hN.N_nonneg⟩

/-- Subtracting occupied indices (DENSEFOUR l.65–68). -/
theorem sub_bound (hN : c.Cut N) (hdiv : c.DivCut N 3) (Y V W : Fin 3) (hYV : Y ≠ V) (hYW : Y ≠ W)
    (hVW : V ≠ W) (t : ℤ) (ht0 : 0 ≤ t) (htu : ∀ i, t ≤ c.uu 3 i) (hF : (c.Fm N 3 Y).Nonempty) :
    t + 1 - (if t + 1 ∈ c.Fm N 3 W then 1 else 0) ≤ c.zz N 3 0 + c.zz N 3 1 + c.zz N 3 2 := by
  classical
  have h3 : (0 : ℤ) < 3 := by norm_num
  obtain ⟨j0, hj0⟩ := hF
  have hB : t + 1 ≤ N / 3 := by have := Fm_range Y hj0; have := htu Y; omega
  set O := (Icc 0 (t + 1)).filter (fun j => 3 * j ∈ c.defic V 0 N)
  have hO : (O.card : ℤ) + ((c.Cm N 3 V).filter (· ≤ t + 1)).card = t + 2 := by
    have e := card_filter_add_card_filter_not (s := Icc 0 (t + 1)) (fun j => 3 * j ∈ c.defic V 0 N)
    have e2 : (Icc 0 (t + 1)).filter (fun j => ¬ 3 * j ∈ c.defic V 0 N) =
        (c.Cm N 3 V).filter (· ≤ t + 1) := by
      ext j; simp only [Cm, mem_filter, mem_Icc]; constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, by omega⟩, h3⟩, h2⟩
      · rintro ⟨⟨⟨h1, _⟩, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩
    rw [e2] at e
    change O.card + _ = _ at e
    have : ((Icc (0 : ℤ) (t + 1)).card : ℤ) = t + 2 := by rw [Int.card_Icc]; omega
    omega
  have hOne : O.Nonempty := ⟨0, by
    simp only [O, mem_filter, mem_Icc]; exact ⟨⟨le_refl _, by omega⟩, by simpa using zero_mem_defic hN V⟩⟩
  have hsub : c.Fm N 3 Y + O.image (fun b => -b) ⊆ c.Cm N 3 W := by
    intro x hx
    obtain ⟨j, hj, b, hb, hxe⟩ := mem_add.1 hx
    obtain ⟨j', hj', hb'⟩ := mem_image.1 hb
    rw [← hxe, ← hb']
    simp only [O, mem_filter, mem_Icc] at hj'
    have hjr := Fm_range Y hj; have := htu Y
    simp only [Cm, mem_filter, mem_Icc]
    refine ⟨⟨by omega, by omega⟩, fun hin => ?_⟩
    exact Fm_no_rep Y W V hYW hYV hVW.symm hj hin hj'.2 (by ring)
  have c1 := card_le_card hsub
  have c1' := card_sub_ge _ _ ⟨j0, hj0⟩ hOne
  -- `c_V ≥ c_V(t+1) + f_W − [t+1 ∈ F_W]`
  have c2 : (((c.Cm N 3 V).filter (· ≤ t + 1)).card : ℤ) + (c.Fm N 3 W).card -
      (if t + 1 ∈ c.Fm N 3 W then 1 else 0) ≤ (c.Cm N 3 V).card := by
    have hFW := Fm_sub_Cm_any (by norm_num : (0 : ℤ) < 3) hN W V hVW.symm
    have hd : Disjoint ((c.Cm N 3 V).filter (· ≤ t + 1)) ((c.Fm N 3 W).filter (fun x => ¬ x ≤ t + 1)) := by
      rw [disjoint_left]; intro x hx hx'; exact (mem_filter.1 hx').2 (mem_filter.1 hx).2
    have hs : (c.Cm N 3 V).filter (· ≤ t + 1) ∪ (c.Fm N 3 W).filter (fun x => ¬ x ≤ t + 1) ⊆
        c.Cm N 3 V := union_subset (filter_subset _ _) ((filter_subset _ _).trans hFW)
    have k1 := card_le_card hs
    rw [card_union_of_disjoint hd] at k1
    have k2 := card_filter_add_card_filter_not (s := c.Fm N 3 W) (· ≤ t + 1)
    have k3 : ((c.Fm N 3 W).filter (· ≤ t + 1)).card ≤ if t + 1 ∈ c.Fm N 3 W then 1 else 0 := by
      split_ifs with hm
      · apply card_le_one.2; intro a ha b hb
        have := Fm_range W (mem_filter.1 ha).1; have := Fm_range W (mem_filter.1 hb).1
        have := htu W; have := (mem_filter.1 ha).2; have := (mem_filter.1 hb).2; omega
      · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
        intro x hx hle; apply hm
        have := Fm_range W hx; have := htu W
        rwa [show x = t + 1 by omega] at hx
    push_cast at k3
    split_ifs at k3 ⊢ <;> omega
  have c3 := card_le_card (Fm_sub_Cm_any (by norm_num : (0 : ℤ) < 3) hN V Y hYV.symm)
  have hb : ∀ i, 0 ≤ c.bb N 3 i := fun i => Int.natCast_nonneg _
  have hsum := sum3 (c.zz N 3) Y V W hYV hYW hVW
  rw [← hsum]
  unfold zz
  have := hb Y; have := hb V; have := hb W
  push_cast at c1 c1' c3 ⊢
  split_ifs at c2 ⊢ <;> omega

/-- Pairing `1, …, t` against the reversed list (DENSEFOUR l.71). -/
theorem pair_count (hN : c.Cut N) (Y V W : Fin 3) (hYV : Y ≠ V) (hYW : Y ≠ W) (hVW : V ≠ W) (t : ℤ)
    (hF : t + 1 ∈ c.Fm N 3 Y) :
    t ≤ (((c.Cm N 3 V).filter (· ≤ t)).card : ℤ) + ((c.Cm N 3 W).filter (· ≤ t)).card := by
  classical
  have hB := (Fm_range Y hF).2
  set A1 := (Icc 1 t).filter (· ∈ c.Cm N 3 V)
  set A2 := (Icc 1 t).filter (fun j => t + 1 - j ∈ c.Cm N 3 W)
  have hcov : Icc 1 t ⊆ A1 ∪ A2 := by
    intro j hj
    simp only [A1, A2, mem_union, mem_filter]
    by_contra hn; push Not at hn
    obtain ⟨h1, h2⟩ := hn
    have hjr := mem_Icc.1 hj
    have k1 : 3 * j ∈ c.defic V 0 N := by
      by_contra hk; exact h1 hj (by simp only [Cm, mem_filter, mem_Icc]; exact ⟨⟨by omega, by omega⟩, hk⟩)
    have k2 : 3 * (t + 1 - j) ∈ c.defic W 0 N := by
      by_contra hk; exact h2 hj (by simp only [Cm, mem_filter, mem_Icc]; exact ⟨⟨by omega, by omega⟩, hk⟩)
    exact Fm_no_rep Y V W hYV hYW hVW hF k1 k2 (by ring)
  have c0 := (card_le_card hcov).trans (card_union_le _ _)
  have c1 : A1.card ≤ ((c.Cm N 3 V).filter (· ≤ t)).card := by
    apply card_le_card; intro j hj; simp only [A1, mem_filter, mem_Icc] at hj ⊢; exact ⟨hj.2, hj.1.2⟩
  have c2 : A2.card ≤ ((c.Cm N 3 W).filter (· ≤ t)).card := by
    apply card_le_card_of_injOn (fun j => t + 1 - j)
    · intro j hj; simp only [A2, coe_filter, mem_Icc, Set.mem_ofPred_eq] at hj
      simp only [coe_filter, Set.mem_ofPred_eq]; exact ⟨hj.2, by omega⟩
    · intro a _ b _ hab; simp only at hab; omega
  have : t ≤ ((Icc (1 : ℤ) t).card : ℤ) := by rw [Int.card_Icc]; omega
  push_cast at c0 c1 c2; omega

/-- `Z₀ ≥ Σ c_i(t)` when every `u_i ≥ t` (DENSEFOUR l.71). -/
theorem Z0_ge_low (hN : c.Cut N) (t : ℤ) (htu : ∀ i, t ≤ c.uu 3 i) :
    (((c.Cm N 3 0).filter (· ≤ t)).card : ℤ) + ((c.Cm N 3 1).filter (· ≤ t)).card +
      ((c.Cm N 3 2).filter (· ≤ t)).card ≤ c.zz N 3 0 + c.zz N 3 1 + c.zz N 3 2 := by
  classical
  have h3 : (0 : ℤ) < 3 := by norm_num
  have hup : ∀ i j : Fin 3, i ≠ j → (c.Fm N 3 i).card ≤ ((c.Cm N 3 j).filter (fun x => ¬ x ≤ t)).card := by
    intro i j hij
    apply card_le_card; intro x hx
    simp only [mem_filter]
    exact ⟨Fm_sub_Cm_any h3 hN i j hij hx, by have := Fm_range i hx; have := htu i; omega⟩
  have k0 := hup 0 1 (by decide); have k1 := hup 1 2 (by decide); have k2 := hup 2 0 (by decide)
  have s0 := card_filter_add_card_filter_not (s := c.Cm N 3 0) (· ≤ t)
  have s1 := card_filter_add_card_filter_not (s := c.Cm N 3 1) (· ≤ t)
  have s2 := card_filter_add_card_filter_not (s := c.Cm N 3 2) (· ≤ t)
  have b0 : 0 ≤ c.bb N 3 0 := Int.natCast_nonneg _
  have b1 : 0 ≤ c.bb N 3 1 := Int.natCast_nonneg _
  have b2 : 0 ≤ c.bb N 3 2 := Int.natCast_nonneg _
  unfold zz; omega

theorem exists_min_u (c : LiftCfg p) (h : ℤ) : ∃ X, ∀ i, c.uu h X ≤ c.uu h i := by
  rcases le_total (c.uu h 0) (c.uu h 1) with h01 | h10
  · rcases le_total (c.uu h 0) (c.uu h 2) with h02 | h20
    · exact ⟨0, fun i => by fin_cases i <;> simp <;> omega⟩
    · exact ⟨2, fun i => by fin_cases i <;> simp <;> omega⟩
  · rcases le_total (c.uu h 1) (c.uu h 2) with h12 | h21
    · exact ⟨1, fun i => by fin_cases i <;> simp <;> omega⟩
    · exact ⟨2, fun i => by fin_cases i <;> simp <;> omega⟩

theorem distinct3 (X : Fin 3) : X ≠ X + 1 ∧ X ≠ X + 2 ∧ X + 1 ≠ X + 2 := by
  fin_cases X <;> decide

/-- The final step (DENSEFOUR l.73–75). -/
theorem three_final (hN : c.Cut N) (hdiv : c.DivCut N 3) (X Y Z : Fin 3) (hXY : X ≠ Y) (hXZ : X ≠ Z)
    (hYZ : Y ≠ Z) (t : ℤ) (ht2 : 2 ≤ t) (hZ0 : c.zz N 3 0 + c.zz N 3 1 + c.zz N 3 2 = t + 1)
    (ha : c.aa = 0) (hzX : c.zz N 3 X = t + 1) (hCZ : c.Cm N 3 Z = c.Fm N 3 Y)
    (hCY : c.Cm N 3 Y = c.Fm N 3 Z) (hbY : c.bb N 3 Y = 0) (hvZ : c.vv N 3 Z = 0)
    (hvX : 0 ≤ c.vv N 3 X) (hff : (c.Fm N 3 Z).card ≤ (c.Fm N 3 Y).card)
    (hne : ∃ i, (c.Fm N 3 i).Nonempty) : False := by
  classical
  have h3 : (0 : ℤ) < 3 := by norm_num
  have hFX : c.Fm N 3 X ⊆ c.Fm N 3 Y := hCZ ▸ Fm_sub_Cm_any h3 hN X Z hXZ
  have hYne : (c.Fm N 3 Y).Nonempty := by
    by_contra hy
    rw [not_nonempty_iff_eq_empty] at hy
    have hz : c.Fm N 3 Z = ∅ := by
      rw [← card_eq_zero]; have := card_eq_zero.2 hy; omega
    obtain ⟨i, hi⟩ := hne
    have hX' : c.Fm N 3 X = ∅ := subset_empty.1 (hy ▸ hFX)
    have : i = X ∨ i = Y ∨ i = Z := by
      fin_cases X <;> fin_cases Y <;> fin_cases Z <;> fin_cases i <;> simp at hXY hXZ hYZ ⊢
    rcases this with rfl | rfl | rfl
    · rw [hX'] at hi; simp at hi
    · rw [hy] at hi; simp at hi
    · rw [hz] at hi; simp at hi
  set s := (c.Fm N 3 Y).min' hYne
  have hs : s ∈ c.Fm N 3 Y := min'_mem _ _
  have hsr := Fm_range Y hs
  -- `[0, s−1]` occupied on `Z`
  set O := Icc 0 (s - 1)
  have hOocc : ∀ j ∈ O, 3 * j ∈ c.defic Z 0 N := by
    intro j hj; rw [mem_Icc] at hj
    by_contra hk
    have : j ∈ c.Cm N 3 Z := by simp only [Cm, mem_filter, mem_Icc]; exact ⟨⟨hj.1, by omega⟩, hk⟩
    rw [hCZ] at this; have := min'_le _ _ this; omega
  have hu0 : 0 ≤ c.uu 3 Y := hN.uu_nonneg h3 Y
  have hOne : O.Nonempty := ⟨0, by simp only [O, mem_Icc]; omega⟩
  have hsub : c.Fm N 3 Y + O.image (fun b => -b) ⊆ c.Cm N 3 X := by
    intro x hx
    obtain ⟨j, hj, b, hb, hxe⟩ := mem_add.1 hx
    obtain ⟨j', hj', hb'⟩ := mem_image.1 hb
    rw [← hxe, ← hb']
    have hjr := Fm_range Y hj
    have hjs : s ≤ j := min'_le _ _ hj
    have hj'r := mem_Icc.1 hj'
    simp only [Cm, mem_filter, mem_Icc]
    refine ⟨⟨by omega, by omega⟩, fun hin => ?_⟩
    exact Fm_no_rep Y X Z hXY.symm hYZ hXZ hj hin (hOocc j' hj') (by ring)
  have c1 := card_le_card hsub
  have c1' := card_sub_ge _ _ hYne hOne
  have hOc : (O.card : ℤ) = s := by simp only [O]; rw [Int.card_Icc]; omega
  have cX := card_le_card hFX
  have hbX : 0 ≤ c.bb N 3 X := Int.natCast_nonneg _
  -- `z_X ≥ s − 1 ≥ u_Y`, so `u_Y ≤ t + 1`
  have hzX' : (s : ℤ) - 1 ≤ c.zz N 3 X := by unfold zz; push_cast at *; omega
  have huY : c.uu 3 Y ≤ t + 1 := by omega
  -- `z_Y = f_Z − f_Y ≤ 0`
  have hzY : c.zz N 3 Y ≤ 0 := by unfold zz; rw [hCY, hbY]; push_cast; omega
  have hb3 := budget3 hN hdiv Y X Z hXY.symm hYZ hXZ
  rw [hZ0, ha, hvZ] at hb3
  omega

/-- **DENSEFOUR, divisor three** (l.59): all `F_i` are empty. -/
theorem dense_three (hN : c.Cut N) (hdiv : c.DivCut N 3) (hS : c.SizeHyp 3) :
    ∀ i, c.Fm N 3 i = ∅ := by
  classical
  have h3 : (0 : ℤ) < 3 := by norm_num
  by_contra hcon
  push Not at hcon
  obtain ⟨Y0, hY0⟩ := hcon
  have hY0' : (c.Fm N 3 Y0).Nonempty := hY0
  obtain ⟨X, hX⟩ := exists_min_u c 3
  set t := c.uu 3 X with htdef
  have ht0 : 0 ≤ t := hN.uu_nonneg h3 X
  have ha := aa_nonneg (c := c)
  obtain ⟨dX1, dX2, d12⟩ := distinct3 X
  have hbX := budget3 hN hdiv X (X + 1) (X + 2) dX1 dX2 d12
  have hpairX := zz_pair_nonneg h3 hN (X + 1) (X + 2) d12
  have hsumX := sum3 (c.zz N 3) X (X + 1) (X + 2) dX1 dX2 d12
  have v1 := vv_nonneg hN hS h3 (X + 1); have v2 := vv_nonneg hN hS h3 (X + 2)
  have hup : c.zz N 3 0 + c.zz N 3 1 + c.zz N 3 2 ≤ t + 1 - c.aa := by omega
  -- Step 1: `Z₀ ≥ t + 1`
  have hlow : t + 1 ≤ c.zz N 3 0 + c.zz N 3 1 + c.zz N 3 2 := by
    by_contra hlt; push Not at hlt
    obtain ⟨dY1, dY2, dY12⟩ := distinct3 Y0
    have m1 : t + 1 ∈ c.Fm N 3 (Y0 + 1) := by
      have := sub_bound hN hdiv Y0 (Y0 + 2) (Y0 + 1) dY2 dY1 dY12.symm t ht0 hX hY0'
      by_contra hm; simp only [hm, ite_false] at this; omega
    have m2 : t + 1 ∈ c.Fm N 3 (Y0 + 2) := by
      have := sub_bound hN hdiv Y0 (Y0 + 1) (Y0 + 2) dY1 dY2 dY12 t ht0 hX hY0'
      by_contra hm; simp only [hm, ite_false] at this; omega
    have m0 : t + 1 ∈ c.Fm N 3 Y0 := by
      have := sub_bound hN hdiv (Y0 + 1) (Y0 + 2) Y0 dY12 dY1.symm dY2.symm t ht0 hX ⟨_, m1⟩
      by_contra hm; simp only [hm, ite_false] at this; omega
    have hall : ∀ i, c.uu 3 i ≤ t := by
      intro i
      have : i = Y0 ∨ i = Y0 + 1 ∨ i = Y0 + 2 := by fin_cases Y0 <;> fin_cases i <;> simp
      rcases this with rfl | rfl | rfl
      · have := Fm_range _ m0; omega
      · have := Fm_range _ m1; omega
      · have := Fm_range _ m2; omega
    obtain ⟨i0, hi0⟩ := exists_max c
    have ht2 : 2 ≤ t := le_trans (hS.lasthole i0 hi0) (hall i0)
    have p0 := pair_count hN Y0 (Y0 + 1) (Y0 + 2) dY1 dY2 dY12 t m0
    have p1 := pair_count hN (Y0 + 1) (Y0 + 2) Y0 dY12 dY1.symm dY2.symm t m1
    have p2 := pair_count hN (Y0 + 2) Y0 (Y0 + 1) dY2.symm dY12.symm dY1 t m2
    have hZl := Z0_ge_low hN t hX
    have hs3 := sum3 (fun i => (((c.Cm N 3 i).filter (· ≤ t)).card : ℤ)) Y0 (Y0 + 1) (Y0 + 2) dY1 dY2 dY12
    omega
  have hZ0 : c.zz N 3 0 + c.zz N 3 1 + c.zz N 3 2 = t + 1 := by omega
  have ha0 : c.aa = 0 := by omega
  rw [hZ0, ha0] at hbX
  have hv1 : c.vv N 3 (X + 1) = 0 := by omega
  have hv2 : c.vv N 3 (X + 2) = 0 := by omega
  have hzX : c.zz N 3 X = t + 1 := by omega
  have hz12 : c.zz N 3 (X + 1) + c.zz N 3 (X + 2) = 0 := by omega
  -- `C_{X+1} = F_{X+2}`, `C_{X+2} = F_{X+1}`, `b = 0`
  have f1 := Fm_sub_Cm_any h3 hN (X + 2) (X + 1) d12.symm
  have f2 := Fm_sub_Cm_any h3 hN (X + 1) (X + 2) d12
  have k1 := card_le_card f1; have k2 := card_le_card f2
  have b1 : 0 ≤ c.bb N 3 (X + 1) := Int.natCast_nonneg _
  have b2 : 0 ≤ c.bb N 3 (X + 2) := Int.natCast_nonneg _
  unfold zz at hz12
  have hC1 : c.Cm N 3 (X + 1) = c.Fm N 3 (X + 2) := (eq_of_subset_of_card_le f1 (by omega)).symm
  have hC2 : c.Cm N 3 (X + 2) = c.Fm N 3 (X + 1) := (eq_of_subset_of_card_le f2 (by omega)).symm
  have hb1 : c.bb N 3 (X + 1) = 0 := by omega
  have hb2 : c.bb N 3 (X + 2) = 0 := by omega
  -- `e_{X+1} = e_{X+2} = 0`, so `X` has maximal size and `t ≥ 2`
  have e1 : c.ee (X + 1) = 0 := by
    have := gg_nonneg hN (X + 1 + 1); have := gg_nonneg hN (X + 1 + 2)
    have := hS.e_nonneg (X + 1); have := oo_nonneg (c := c) h3 (X + 1); unfold vv at hv1; omega
  have e2 : c.ee (X + 2) = 0 := by
    have := gg_nonneg hN (X + 2 + 1); have := gg_nonneg hN (X + 2 + 2)
    have := hS.e_nonneg (X + 2); have := oo_nonneg (c := c) h3 (X + 2); unfold vv at hv2; omega
  have hmax : ∀ j, c.sz j ≤ c.sz X := by
    intro j
    have eX := hS.e_nonneg X
    have : j = X ∨ j = X + 1 ∨ j = X + 2 := by fin_cases X <;> fin_cases j <;> simp
    unfold ee at e1 e2 eX
    rcases this with rfl | rfl | rfl <;> omega
  have ht2 : 2 ≤ t := hS.lasthole X hmax
  have hvX := vv_nonneg hN hS h3 X
  rcases le_total (c.Fm N 3 (X + 2)).card (c.Fm N 3 (X + 1)).card with hle | hle
  · exact three_final hN hdiv X (X + 1) (X + 2) dX1 dX2 d12 t ht2 hZ0 ha0 hzX hC2 hC1 hb1 hv2 hvX
      hle ⟨_, hY0'⟩
  · exact three_final hN hdiv X (X + 2) (X + 1) dX2 dX1 d12.symm t ht2 hZ0 ha0 hzX hC1 hC2 hb2 hv1
      hvX hle ⟨_, hY0'⟩

/-- The claim in low coordinates (DENSEFOUR l.59): every low point `x` of side `i` with
`(q+1)₊ ≤ x ≤ N − m_i` has `m_i + x ≢ 0 (mod 3)`. -/
theorem dense_three_low (hN : c.Cut N) (hdiv : c.DivCut N 3) (hS : c.SizeHyp 3) (i : Fin 3) (x : ℤ)
    (hx : x ∈ c.S i) (hx1 : c.qp ≤ x) (hx2 : x ≤ N - c.m i) : ¬ (3 : ℤ) ∣ c.m i + x := by
  intro hd
  obtain ⟨hI, he⟩ := mult_index (by norm_num) hN i x hx1 hx2 hd
  have : (c.m i + x) / 3 ∈ c.Fm N 3 i := by
    simp only [Fm, mem_filter]; exact ⟨hI, by rw [he]; exact hx⟩
  rw [dense_three hN hdiv hS i] at this; simp at this

end LiftCfg




end BridgePlan.HalfA

-- ===== DenseExtremal =====

/-!
# DENSEFOUR for lifted extremal failures (both conclusions), from block B2's `loss_ge_three`
-/

open Finset

namespace BridgePlan.HalfA

open LowDensity

/-- The size hypotheses of DENSEFOUR hold for a lifted extremal failure. -/
theorem sizeHyp_of_extremal (hL3 : LossGeThreeStmt) {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}
    (hE : Extremal A B C) (c : LiftCfg p) (hc : c.IsLiftOf (side A B C)) (hr : 10 ≤ trioR A B C)
    {N h : ℤ} (hh : 0 < h) (hN : c.Cut N) (hdiv : c.DivCut N h) : c.SizeHyp h := by
  have hrr := c.r_of_lift hc
  have hge := c.size_ge_of_lift hE hc
  have hp2 : p ≠ 2 := by
    intro hp2
    have h0 := hge 0; have h1 := hge 1; have h2 := hge 2
    unfold LiftCfg.r LiftCfg.sz at h0 h1 h2 hrr
    subst hp2; omega
  obtain ⟨kp, hkp⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
  exact {
    e_nonneg := fun i => by have := hge i; unfold LiftCfg.ee; omega
    e_even := by
      refine ⟨(p - 4 * c.r - 9 : ℤ) / 2, ?_⟩
      unfold LiftCfg.ee LiftCfg.r LiftCfg.sz at *
      omega
    D_odd := by
      refine ⟨c.L 0 + c.L 1 + c.L 2 - 3 * kp - 2, ?_⟩
      unfold LiftCfg.D LiftCfg.P; push_cast [hkp]; ring
    lasthole := fun i hi =>
      LiftCfg.uu_ge_two hh hN hdiv i (lastHoleLift_proved hL3 p A B C c hE hc hr i hi) }

/-- **DENSEFOUR at divisor three** for a lifted extremal failure (DENSEFOUR l.59). -/
theorem dense_three_extremal (hL3 : LossGeThreeStmt) {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}
    (hE : Extremal A B C) (c : LiftCfg p) (hc : c.IsLiftOf (side A B C)) (hr : 10 ≤ trioR A B C)
    (N : ℤ) (hN : c.Cut N) (hdiv : c.DivCut N 3) (i : Fin 3) (x : ℤ) (hx : x ∈ c.S i)
    (hx1 : c.qp ≤ x) (hx2 : x ≤ N - c.m i) : ¬ (3 : ℤ) ∣ c.m i + x :=
  LiftCfg.dense_three_low hN hdiv (sizeHyp_of_extremal hL3 hE c hc hr (by norm_num) hN hdiv) i x hx
    hx1 hx2

end BridgePlan.HalfA
