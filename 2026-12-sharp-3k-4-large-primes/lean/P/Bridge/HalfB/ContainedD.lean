import P.Bridge.HalfB.ContainedC

/-!
# Block `HalfB`: Proposition w8b-contained, the identification and the proposition

* `ident_AB`: the identification of `A` and `B` (see ContainedC.lean) ends in a contradiction.
* `contained`: **Proposition w8b-contained**: it is impossible that `α_a ≤ min(t_b, t_c)` and
  `α_b ≤ t_a` (labels `α_a ≥ α_b ≥ α_c`).
-/

open Finset
open scoped Pointwise

namespace BridgePlan.HalfB

open LowDensity Local Config

set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {K : Config p} {N : ℤ}

namespace ContArith
theorem last_arith (q z Pa Pb Pc sa sb sc σa σb σc ψa ψb ψc u B C uz ha hb U : ℤ) (hq : 2 ≤ q) (hz : z ≤ q)
    (ga : q + 1 - 2 * u ≤ ψa) (gb : q + 1 - 2 * B ≤ ψb) (gc : q + 1 - 2 * C ≤ ψc)
    (hpair : B + C ≤ q + 1) (hB : B ≤ Pa) (hC : C ≤ Pa) (hu : u ≤ Pb) (huz : uz + 1 ≤ Pc)
    (hgap : u ≤ uz + (q + 1 - z) - 1)
    (hL : (q + 1) + (q + 1) + z - 2 * (ψa + ψb + ψc) = 3 * (q + 1) - 3 + 2 * (σa + σb + σc))
    (fa : 2 * Pa = q + 1 + (σa + σb + σc) - 2 * σa) (fb : 2 * Pb = q + 1 + (σa + σb + σc) - 2 * σb)
    (fc : 2 * Pc = q + 1 + (σa + σb + σc) - 2 * σc)
    (s0 : 0 ≤ σa) (s1 : 0 ≤ σb) (s2 : 0 ≤ σc)
    (ba : q + 1 = U - 3 * ha - q - 2 + (Pa + Pb + Pc) + Pa + (ψa + ψb + ψc) - ψa)
    (bb : q + 1 = U - 3 * hb - q - 2 + (Pa + Pb + Pc) + Pb + (ψa + ψb + ψc) - ψb)
    (ea : σa = q + 1 - sb - sc) (eb : σb = q + 1 - sa - sc) (ec : σc = q + 1 - sa - sb) :
    σa = 0 ∧ σb = 0 ∧ ha = hb ∧ u = sc ∧ B = sc ∧ ψa = q + 1 - 2 * u ∧ ψb = q + 1 - 2 * B := by
  -- slacks
  obtain ⟨wa, hwa, rfl⟩ : ∃ w, 0 ≤ w ∧ ψa = q + 1 - 2 * u + w := ⟨ψa - (q + 1 - 2 * u), by linarith, by ring⟩
  obtain ⟨wb, hwb, rfl⟩ : ∃ w, 0 ≤ w ∧ ψb = q + 1 - 2 * B + w := ⟨ψb - (q + 1 - 2 * B), by linarith, by ring⟩
  obtain ⟨wc, hwc, rfl⟩ : ∃ w, 0 ≤ w ∧ ψc = q + 1 - 2 * C + w := ⟨ψc - (q + 1 - 2 * C), by linarith, by ring⟩
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = 2 * Pa - (q + 1) + 4 * ((q + 1) - B - C) := ⟨_, rfl⟩
  obtain ⟨ψ', hψ'⟩ : ∃ ψ', ψ' = 3 * (Pb - u) + (Pc + (q + 1) - z - u) := ⟨_, rfl⟩
  have c6 : σa + 2 * σb + χ + ψ' + 2 * (wa + wb + wc) = 3 := by linarith
  have p2 : 2 ≤ ψ' := by linarith
  have χ0 : 0 ≤ χ := by
    rcases le_total (q + 1) (2 * Pa) with h | h <;> linarith
  have hb0 : σb = 0 := by clear * - c6 p2 χ0 s1 s0 hwa hwb hwc; omega
  have hw0 : wa + wb + wc = 0 := by clear * - c6 p2 χ0 s1 s0 hwa hwb hwc; omega
  have hu' : u = Pb := by
    have : 0 ≤ Pb - u := by linarith
    have h3 : 3 * (Pb - u) ≤ 1 := by linarith
    clear * - this h3; omega
  -- `ψ' = q̂ − z − σ_c`, `χ = σ_c − σ_a + 4(q̂ − B − C)`
  have e1 : ψ' = (q + 1) - z - σc := by rw [hψ', hu']; linarith
  have e2 : χ = σc - σa + 4 * ((q + 1) - B - C) := by rw [hχ]; linarith
  have c6' : (q + 1 - z) + 4 * ((q + 1) - B - C) + 2 * (wa + wb + wc) = 3 := by linarith
  have hqz : 2 ≤ q + 1 - z := by linarith
  have hz3 : q + 1 - z = 3 := by clear * - c6' hqz hpair hwa hwb hwc; omega
  have hBC : B + C = q + 1 := by clear * - c6' hqz hz3 hpair hwa hwb hwc; omega
  have hc1 : σc ≤ 1 := by linarith
  have hac : σa ≤ σc := by linarith
  have hwa0 : wa = 0 := by linarith
  have hwb0 : wb = 0 := by linarith
  -- the congruence
  have m1 : U - 3 * ha = 1 - σc := by linarith
  have m2 : U - 3 * hb = 1 + (q + 1 - 2 * B) := by linarith
  have hψB : q + 1 - 2 * B ≤ σc - σa := by linarith
  have hψB' : σa - σc ≤ q + 1 - 2 * B := by linarith
  have key : q + 1 - 2 * B = -σc ∧ σa = 0 := by clear * - m1 m2 hψB hψB' hc1 hac s0 s2; omega
  have hab : ha = hb := by linarith
  have hsc : 2 * sc = q + 1 + σc := by linarith
  have hu2 : 2 * u = q + 1 + σc := by linarith
  refine ⟨key.2, hb0, hab, by linarith, by linarith, by rw [hwa0]; ring, by rw [hwb0]; ring⟩

theorem long1 (q x Pa Pb Pc σa σb σc ψa ψb ψc u B C : ℤ) (hq : 2 ≤ q) (hx : q + 2 ≤ x)
    (ga : q + 1 - 2 * u ≤ ψa) (gb : x - 2 * B ≤ ψb) (gc : x - 2 * C ≤ ψc)
    (hpair : B + C ≤ x) (hB : B ≤ Pa) (hC : C ≤ Pa) (hu : u ≤ Pb) (huc : u ≤ Pc)
    (hL : x + (q + 1) + (q + 1) - 2 * (ψa + ψb + ψc) = 3 * (q + 1) - 3 + 2 * (σa + σb + σc) + 4)
    (fa : 2 * Pa = q + 1 + (σa + σb + σc) - 2 * σa + 2) (fb : 2 * Pb = q + 1 + (σa + σb + σc) - 2 * σb)
    (fc : 2 * Pc = q + 1 + (σa + σb + σc) - 2 * σc)
    (s0 : 0 ≤ σa) (s1 : 0 ≤ σb) (s2 : 0 ≤ σc) :
    x = q + 2 ∧ σb = 0 ∧ σc = 0 ∧ u = Pb ∧ 2 * Pa - x + 4 * (x - B - C) = 1 - σa := by
  obtain ⟨wa, hwa, rfl⟩ : ∃ w, 0 ≤ w ∧ ψa = q + 1 - 2 * u + w := ⟨ψa - (q + 1 - 2 * u), by linarith, by ring⟩
  obtain ⟨wb, hwb, rfl⟩ : ∃ w, 0 ≤ w ∧ ψb = x - 2 * B + w := ⟨ψb - (x - 2 * B), by linarith, by ring⟩
  obtain ⟨wc, hwc, rfl⟩ : ∃ w, 0 ≤ w ∧ ψc = x - 2 * C + w := ⟨ψc - (x - 2 * C), by linarith, by ring⟩
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = 2 * Pa - x + 4 * (x - B - C) := ⟨_, rfl⟩
  obtain ⟨ψ', hψ'⟩ : ∃ ψ', ψ' = 3 * (Pb - u) + (Pc - u) := ⟨_, rfl⟩
  have c6 : σa + 2 * σb + 2 + χ + ψ' + 2 * (wa + wb + wc) = 3 := by linarith
  have p0 : 0 ≤ ψ' := by linarith
  have χ0 : 0 ≤ χ := by rcases le_total x (2 * Pa) with h | h <;> linarith
  have hb0 : σb = 0 := by clear * - c6 p0 χ0 s1 s0 hwa hwb hwc; omega
  have hw0 : wa + wb + wc = 0 := by clear * - c6 p0 χ0 s1 s0 hwa hwb hwc; omega
  have hu' : u = Pb := by
    have : 0 ≤ Pb - u := by linarith
    have h3 : 3 * (Pb - u) ≤ 1 := by linarith
    clear * - this h3; omega
  have hc0 : σc = 0 := by linarith
  have hχ1 : χ = 1 - σa := by linarith
  -- parity and `x ≤ 2P_a`
  have hpar : x = q + 2 + 2 * ((q + 1 - 2 * u + wa) + (x - 2 * B + wb) + (x - 2 * C + wc) + (σa + σb + σc)) := by
    linarith
  have hx2 : x ≤ 2 * Pa := by
    by_contra h; push Not at h
    have : 3 * (x - 2 * Pa) ≤ χ := by linarith
    linarith
  have hxq : x = q + 2 := by clear * - hpar hx2 fa hx hb0 hc0 s0; omega
  exact ⟨hxq, hb0, hc0, hu', by rw [← hχ]; exact hχ1⟩

theorem long2 (q x Pa Pb Pc sa sb sc σa σb σc u B C : ℤ) (hx : x = q + 2)
    (hpair : B + C ≤ x) (hB : B ≤ Pa) (hC : C ≤ Pa) (hBc : B ≤ Pc) (hCb : C ≤ Pb) (hb0 : σb = 0) (hc0 : σc = 0) (hu : u = Pb)
    (hχ : 2 * Pa - x + 4 * (x - B - C) = 1 - σa)
    (fa : 2 * Pa = q + 1 + (σa + σb + σc) - 2 * σa + 2) (fb : 2 * Pb = q + 1 + (σa + σb + σc) - 2 * σb)
    (fc : 2 * Pc = q + 1 + (σa + σb + σc) - 2 * σc) (s0 : 0 ≤ σa)
    (ea : σa = q + 1 - sb - sc) (eb : σb = q + 1 - sa - sc) (ec : σc = q + 1 - sa - sb) :
    2 * sa = q + 2 ∧ B + C = x ∧ 2 * B ≤ q + 2 ∧ 2 * C ≤ q + 2 ∧ u = sa := by
  subst hx hb0 hc0 hu
  have h1 : B + C = q + 2 - 0 := by
    have : 4 * (q + 2 - B - C) = σa - σa := by linarith
    linarith
  have hsa : σa = 1 := by
    rcases (show σa = 0 ∨ 1 ≤ σa by omega) with h | h
    · subst h; linarith
    · have : σa ≤ 1 := by linarith
      omega
  subst hsa
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

end ContArith

theorem five_b' {n : ℤ} (hc : K.CutHyp n) (i : Fin 3) :
    K.aa n i = K.U n - 3 * K.h n i - (K.q + 1) - 1 + K.e i + K.Ptot n + K.P n i +
      (K.ss n 0 + K.ss n 1 + K.ss n 2) - K.ss n i := by
  have := five_b hc i
  fin_cases i <;> simp only [j3, k3, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.reduceAdd] at this ⊢ <;> linarith

namespace S5

variable (hS : S5 K N)
include hS

/-- **Identification of `A` and `B`** is impossible. -/
theorem ident_AB {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hxa : K.aa N a = K.q + 1) (hyb : K.aa N b = K.q + 1) (hzc : K.aa N c ≤ K.q + 1)
    (hta : K.q + 1 ≤ K.t N a) (htb : K.q + 1 ≤ K.t N b) (hσa : K.sg a = 0) (hσb : K.sg b = 0)
    (hTa : K.TT N a = K.Sq c) (hTb : K.TT N b = K.Sq c) (hh : K.h N a = K.h N b)
    (hda : K.d N a = 2 * (K.h N a - K.s c) - 2 - (K.t N a - K.q - 1))
    (hdb : K.d N b = 2 * (K.h N b - K.s c) - 2 - (K.t N b - K.q - 1))
    (hPa : K.Pp N a = 0) (hPb : K.Pp N b = 0) (he : esum (K := K) = 0) : False := by
  classical
  have hn := hS.n_nn
  have hq := hS.q2
  have he0 : ∀ l, K.e l = 0 := by
    have := hS.e0 0; have := hS.e0 1; have := hS.e0 2
    simp only [esum] at he
    intro l; fin_cases l <;> simp <;> omega
  have hmax : ∀ V l, K.x l ≤ K.x V := fun V l => by
    have := he0 l; have := he0 V; simp only [Config.e] at *; omega
  have hVne : ∀ i, (K.V N i).Nonempty := fun i => by
    obtain ⟨y, hy, -⟩ := hS.c3 (k3 i) (hmax _); rw [j3_k3'] at hy; exact ⟨y, hy⟩
  set μ : Fin 3 → ℤ := fun i => (K.V N i).min' (hVne i) with hμ
  have μmem : ∀ i, μ i ∈ K.V N i := fun i => min'_mem _ _
  have μmin : ∀ i, ∀ w ∈ K.V N i, μ i ≤ w := fun i w hw => min'_le _ _ hw
  have μJ : ∀ i, N + 1 ≤ μ i ∧ μ i ≤ K.Qs - N - 1 := fun i => (K.mem_V'.1 (μmem i)).2
  obtain ⟨fa, la, ca, na⟩ := hS.side_facts hab hbc hac hyb hzc hTa hta hda (hmax a) μ μmem μmin
  obtain ⟨fb, lb, cb, nb⟩ := hS.side_facts hab.symm hac hbc hxa hzc hTb htb hdb (hmax b) μ μmem
    μmin
  set Ha := (K.H N a).filter (fun w => w ≤ K.t N a - K.q - 1)
  set Hb := (K.H N b).filter (fun w => w ≤ K.t N b - K.q - 1)
  -- `n` is common
  have hcard : Ha.card = Hb.card := by
    have ea : ((K.H N a).card : ℤ) = Ha.card + K.s c := by
      have := card_filter_add_card_filter_not (s := K.H N a) (fun w => w ≤ K.t N a - K.q - 1)
      have hc := card_TT (K := K) N a
      rw [hTa, card_Sq, uu_eq] at hc
      unfold cnt at hc
      have e2 : (K.H N a).filter (fun w => ¬ w ≤ K.t N a - K.q - 1) =
          (K.H N a).filter (fun w => K.t N a - (K.q + 1) < w) := by
        congr 1; ext w; constructor <;> intro h <;> omega
      rw [e2] at this
      have : ((Ha.card + ((K.H N a).filter (fun w => K.t N a - (K.q + 1) < w)).card : ℕ) : ℤ) =
        (K.H N a).card := by exact_mod_cast this
      push_cast at this; omega
    have eb : ((K.H N b).card : ℤ) = Hb.card + K.s c := by
      have := card_filter_add_card_filter_not (s := K.H N b) (fun w => w ≤ K.t N b - K.q - 1)
      have hc := card_TT (K := K) N b
      rw [hTb, card_Sq, uu_eq] at hc
      unfold cnt at hc
      have e2 : (K.H N b).filter (fun w => ¬ w ≤ K.t N b - K.q - 1) =
          (K.H N b).filter (fun w => K.t N b - (K.q + 1) < w) := by
        congr 1; ext w; constructor <;> intro h <;> omega
      rw [e2] at this
      have : ((Hb.card + ((K.H N b).filter (fun w => K.t N b - (K.q + 1) < w)).card : ℕ) : ℤ) =
        (K.H N b).card := by exact_mod_cast this
      push_cast at this; omega
    have : K.h N a = ((K.H N a).card : ℤ) := rfl
    have : K.h N b = ((K.H N b).card : ℤ) := rfl
    have : (Ha.card : ℤ) = Hb.card := by omega
    exact_mod_cast this
  have h0a : (0 : ℤ) ∈ Ha := mem_filter.2 ⟨zero_mem_H hn a, by omega⟩
  -- `t_a = t_b`, `H'_a = H'_b`, `V_a = V_b`
  have key : K.t N a = K.t N b ∧ (∀ w, w ∈ Ha ↔ w ∈ Hb) ∧
      (∀ w ∈ K.J N, w ∈ K.V N a ↔ w ∈ K.V N b) := by
    rcases (show Ha.card = 1 ∨ 2 ≤ Ha.card by have := card_pos.2 ⟨_, h0a⟩; omega) with h1 | h2
    · obtain ⟨ta, da⟩ := na h1
      obtain ⟨tb, db⟩ := nb (by omega)
      have hs1 : ∀ {H : Finset ℤ}, H.card = 1 → (0 : ℤ) ∈ H → ∀ w, w ∈ H ↔ w = 0 := by
        intro H hc h0 w
        obtain ⟨u, hu⟩ := card_eq_one.1 hc
        rw [hu] at h0 ⊢; rw [mem_singleton] at h0 ⊢; rw [h0]
      have h0b : (0 : ℤ) ∈ Hb := mem_filter.2 ⟨zero_mem_H hn b, by omega⟩
      refine ⟨by omega, fun w => by rw [hs1 h1 h0a, hs1 (by omega) h0b], fun w hw => ?_⟩
      rw [refl' (K := K) hab.symm hac hbc db hw, refl' (K := K) hab hbc hac da hw]
    · obtain ⟨cla, ta, ea⟩ := ca h2
      obtain ⟨clb, tb, eb⟩ := cb (by omega)
      -- `μ_a = μ_b`
      have aA : ∀ {w}, w ∈ K.J N → K.Qs - μ b < w → w ∈ K.V N c := fun hw hgt =>
        K.above_a hac hbc.symm hab (μmem c) (μmem b) (μmin b) ea hw hgt
      have aB : ∀ {w}, w ∈ K.J N → K.Qs - μ a < w → w ∈ K.V N c := fun hw hgt =>
        K.above_a hbc hac.symm hab.symm (μmem c) (μmem a) (μmin a) eb hw hgt
      have nA := K.top_not hac hbc.symm hab hn (μmem b)
      have nB := K.top_not hbc hac.symm hab.symm hn (μmem a)
      have inJ : ∀ i, K.Qs - μ i ∈ K.J N := fun i => by
        have := μJ i; simp only [Config.J, mem_Icc]; omega
      have hμ : μ a = μ b := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact nB (aA (inJ a) (by omega))
        · exact nA (aB (inJ b) (by omega))
      set k := K.Qs - μ c - μ b with hk
      have hkb : K.Qs - μ c - μ a = k := by rw [hk, hμ]
      have eb0 := eb
      rw [hkb] at clb tb eb lb
      obtain ⟨tt, hH, hred⟩ := Tight.tight_same cla clb ta tb (by omega) (by omega) hcard
      have tt' : K.t N a = K.t N b := by omega
      refine ⟨tt', hH, fun w hw => ?_⟩
      have redI : ∀ (W : Fin 3) j, j ∈ K.redC N W (μ c) k ↔ 0 ≤ j ∧ j ≤ k ∧ K.Qs - μ c - j ∈ K.V N W :=
        fun W j => by simp only [Config.redC, mem_filter, mem_Icc, and_assoc]
      have hwJ := hw; simp only [Config.J, mem_Icc] at hwJ
      by_cases hlo : w < μ a
      · constructor
        · intro h; have := μmin a w h; omega
        · intro h; have := μmin b w h; omega
      by_cases hhi : K.Qs - μ c < w
      · exact ⟨fun _ => K.above_b hac hbc.symm hab (μmem c) (μmem b) (μmin c) ea hw hhi,
          fun _ => K.above_b hbc hac.symm hab.symm (μmem c) (μmem a) (μmin c) eb0 hw hhi⟩
      · have e := hred (K.Qs - μ c - w)
        rw [redI, redI, sub_sub_cancel] at e
        constructor
        · intro h; exact (e.2 ⟨by omega, by omega, h⟩).2.2
        · intro h; exact (e.1 ⟨by omega, by omega, h⟩).2.2
  obtain ⟨tt, hH', hV⟩ := key
  -- `H_a = H_b`
  have hH : ∀ w, w ∈ K.H N a ↔ w ∈ K.H N b := by
    intro w
    rw [fa w, fb w, ← tt]
    have := hH' w
    simp only [Ha, Hb, mem_filter, ← tt] at this
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · exact Or.inl ⟨h1, (this.1 ⟨h2, h1⟩).1⟩
      · exact Or.inr h
    · rintro (⟨h1, h2⟩ | h)
      · exact Or.inl ⟨h1, (this.2 ⟨h2, h1⟩).1⟩
      · exact Or.inr h
  -- `m_a = m_b`, `L_a = L_b`
  have ea := K.aa_eq N hab hbc hac
  have eb := K.aa_eq N hab.symm hac hbc
  have hmm : K.m a = K.m b := by omega
  have hLL : K.L a = K.L b := by have := K.L_sub_Qs a; have := K.L_sub_Qs b; omega
  -- low parts
  have Jc1 : K.JJ c = K.Sq a := JJ_eq (by omega) hac.symm hab (Ne.symm hbc) hσb
  have Jc2 : K.JJ c = K.Sq b := JJ_eq (by omega) hbc.symm hab.symm (Ne.symm hac) hσa
  have hlow : ∀ s, 0 ≤ s → s ≤ K.q → (s ∈ K.S a ↔ s ∈ K.S b) := by
    intro s h0 hs
    have e : s ∈ K.Sq a ↔ s ∈ K.Sq b := by rw [← Jc1, ← Jc2]
    simp only [Sq, mem_filter] at e
    constructor
    · intro h; exact (e.1 ⟨h, hs⟩).1
    · intro h; exact (e.2 ⟨h, hs⟩).1
  have full : ∀ i, K.Pp N i = 0 → ∀ s, K.q + 1 ≤ s → s ≤ N - K.m i → s ∈ K.S i := by
    intro i hP s h1 h2; by_contra hs
    have : s ∈ (Icc (K.q + 1) (N - K.m i)) \ K.S i := mem_sdiff.2 ⟨mem_Icc.2 ⟨h1, h2⟩, hs⟩
    unfold Pp at hP
    have := card_pos.2 ⟨_, this⟩; omega
  have hQ := K.L_sub_Qs a
  have hwin := hS.hc.Qs_ge
  have hDa := hS.hc.D_le a
  have transfer : ∀ s, s ∈ K.S a ↔ s ∈ K.S b := by
    intro s
    by_cases hs0 : 0 ≤ s ∧ s ≤ K.L a
    swap
    · constructor
      · intro h; have := K.sub a h; simp only [mem_Icc] at this; exact absurd this hs0
      · intro h; have := K.sub b h; simp only [mem_Icc] at this; exact absurd ⟨this.1, by omega⟩ hs0
    obtain ⟨s0, sL⟩ := hs0
    by_cases c2 : s ≤ K.q
    · exact hlow s s0 c2
    have hma : K.m a = K.D a - K.q := rfl
    by_cases c3 : s ≤ N - K.m a
    · exact ⟨fun _ => full b hPb s (by omega) (by omega), fun _ => full a hPa s (by omega) c3⟩
    by_cases c4 : s ≤ K.L a - N - 1
    · have hJ : K.L a - s ∈ K.J N := by simp only [Config.J, mem_Icc]; omega
      rw [← mem_V_iff s0 sL hJ, ← mem_V_iff (n := N) (i := b) s0 (by omega)
        (by rw [← hLL]; exact hJ), ← hLL]
      exact hV _ hJ
    · have hnN : K.L a - s ≤ N := by omega
      rw [← mem_H_iff' (n := N) s0 sL hnN, ← mem_H_iff' (n := N) (i := b) s0 (by omega)
        (by rw [← hLL]; exact hnN), ← hLL]
      exact hH _
  exact hS.ident a b hab (by ext s; exact transfer s) (Or.inl (he0 a))

/-- `u_b(α_a) = u_b(q̂)` when `α_a = q̂ + 1` (`q̂ ∉ T_b`). -/
theorem uu_skip {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hα : K.aa N a = K.q + 2) : K.uu N b (K.aa N a) = K.uu N b (K.q + 1) := by
  rw [uu_eq, uu_eq, hα]
  have := hS.not_mem_top hab.symm hac hbc
  rw [hα] at this
  rw [cnt_skip (H := K.H N b) (u := K.t N b - (K.q + 2)) (by convert this using 2)]
  congr 1; ring

/-- **Proposition w8b-contained**: with `α_a ≥ α_b ≥ α_c`, it is impossible that
`α_a ≤ min(t_b, t_c)` and `α_b ≤ t_a`. -/
theorem contained (hI : IntegerLemma) {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : K.aa N b ≤ K.aa N a) (h2 : K.aa N c ≤ K.aa N b) (hxb : K.aa N a ≤ K.t N b)
    (hxc : K.aa N a ≤ K.t N c) (hya : K.aa N b ≤ K.t N a) : False := by
  have hn := hS.n_nn
  have hq := hS.q2
  obtain ⟨hy, he, halt⟩ := hS.tail hI hab hbc hac h1 h2
  obtain ⟨-, hPb, hPc⟩ := hS.tail_a hab hbc hac h1 h2
  have ga := hS.five_g'' hab hbc hac (K.aa N b) (by omega) le_rfl h2 hya
  have gb := hS.five_g'' hab.symm hac hbc (K.aa N a) (by omega) le_rfl (by omega) hxb
  have gc := hS.five_g'' hac.symm hab hbc.symm (K.aa N a) (by omega) le_rfl h1 hxc
  have hpair := uu_pair (K := K) (n := N) hab hbc hac (by omega)
  have uB := hS.uu_le_P (a := b) (X := a) (Y := c) hab.symm hac hbc (v := K.aa N a) le_rfl
  have uC := hS.uu_le_P (a := c) (X := a) (Y := b) hac.symm hab hbc.symm (v := K.aa N a) le_rfl
  have uU := hS.uu_le_P (a := a) (X := b) (Y := c) hab hbc hac (v := K.aa N b) le_rfl
  have uZ := hS.uu_le_P (a := a) (X := c) (Y := b) hac hbc.symm hab (v := K.aa N c) le_rfl
  have hL := five_b_sum hS.hc
  rw [← sum3 (fun i => K.aa N i) hab hbc hac, ← sum3 (fun i => K.ss N i) hab hbc hac] at hL
  have hAp : K.Ap N = K.Pp N a := by
    have := sum3 (fun i => K.Pp N i) hab hbc hac; simp only [Ap]; linarith
  have hSg : Sg (K := K) = K.sg a + K.sg b + K.sg c := by
    have := sum3 (fun i => K.sg i) hab hbc hac; simp only [Sg]; linarith
  have fa := five_a hS.hc a; have fb := five_a hS.hc b; have fc := five_a hS.hc c
  rw [hPb] at fb; rw [hPc] at fc
  have sa := sg_nonneg hS.hc a; have sb := sg_nonneg hS.hc b; have sc := sg_nonneg hS.hc c
  have ssa : K.ss N a = K.d N a + K.t N a - 2 * K.h N a + 2 := rfl
  have ssb : K.ss N b = K.d N b + K.t N b - 2 * K.h N b + 2 := rfl
  have ea := sg_eq (K := K) hab hbc hac
  have eb := sg_eq (K := K) hab.symm hac hbc
  have ec := sg_eq (K := K) hac.symm hab hbc.symm
  rcases halt with ⟨hxq, hzq, hA1⟩ | ⟨hxq, hzq, hA0⟩
  · -- a longer first tail
    rw [hA1] at hAp
    rw [← hAp] at fa
    rw [if_neg (by omega)] at uB uC
    rw [if_neg (by omega)] at uU uZ
    rw [hzq, ← hy] at uZ
    obtain ⟨hx2, hb0, hc0, hu, hχ⟩ := ContArith.long1 K.q (K.aa N a) (K.P N a) (K.P N b) (K.P N c)
      (K.sg a) (K.sg b) (K.sg c) (K.ss N a) (K.ss N b) (K.ss N c) (K.uu N a (K.aa N b))
      (K.uu N b (K.aa N a)) (K.uu N c (K.aa N a)) hq (by omega) (by linarith)
      (by linarith) (by linarith) hpair (by linarith) (by linarith) (by linarith) (by linarith)
      (by rw [hy, hzq, he, hA1, hSg] at hL; linarith) (by rw [hSg] at fa; linarith)
      (by rw [hSg] at fb; linarith) (by rw [hSg] at fc; linarith) sa sb sc
    have sk1 := hS.uu_skip hab hbc hac hx2
    have sk2 := hS.uu_skip hac hbc.symm hab hx2
    have vB := hS.uu_le_P (a := b) (X := c) (Y := a) hbc hac.symm hab.symm (v := K.q + 1) (by omega)
    have vC := hS.uu_le_P (a := c) (X := b) (Y := a) hbc.symm hab.symm hac.symm (v := K.q + 1)
      (by omega)
    rw [if_neg (by omega)] at vB vC
    obtain ⟨hsa, hBC, hB2, hC2, hus⟩ := ContArith.long2 K.q (K.aa N a) (K.P N a) (K.P N b) (K.P N c)
      (K.s a) (K.s b) (K.s c) (K.sg a) (K.sg b) (K.sg c) (K.uu N a (K.aa N b))
      (K.uu N b (K.aa N a)) (K.uu N c (K.aa N a)) hx2 hpair (by linarith) (by linarith)
      (by rw [sk1]; linarith) (by rw [sk2]; linarith) hb0 hc0 hu hχ
      (by rw [hSg] at fa; linarith) (by rw [hSg] at fb; linarith) (by rw [hSg] at fc; linarith) sa
      ea eb ec
    exact hS.long_sets hab hbc hac hx2 hy (by omega) hb0 hc0 hsa hBC (by omega) (by omega)
      (by rw [← hy]; exact hus)
  · -- the last lengths
    rw [hA0] at hAp
    rw [← hAp] at fa
    rw [if_neg (by omega)] at uB uC
    rw [if_neg (by omega)] at uU
    rw [if_pos (by omega)] at uZ
    have hgap : K.uu N a (K.aa N b) ≤ K.uu N a (K.aa N c) + (K.aa N b - K.aa N c) - 1 := by
      rw [uu_eq, uu_eq]
      have := cnt_gap (H := K.H N a) (u := K.t N a - K.aa N b) (u' := K.t N a - K.aa N c)
        (by omega) (hS.not_mem_top hab hbc hac)
      linarith
    have ba := five_b' hS.hc a
    have bb := five_b' hS.hc b
    have hPt : K.Ptot N = K.P N a + K.P N b + K.P N c := by
      have := sum3 (fun i => K.P N i) hab hbc hac; simp only [Ptot]; linarith
    have hΨ := sum3 (fun i => K.ss N i) hab hbc hac
    have e0 : ∀ l, K.e l = 0 := by
      have := hS.e0 0; have := hS.e0 1; have := hS.e0 2
      simp only [esum] at he
      intro l; fin_cases l <;> simp <;> omega
    rw [e0, hPt, ← hΨ] at ba
    rw [e0, hPt, ← hΨ] at bb
    obtain ⟨σa0, σb0, hh, hus, hBs, hψa, hψb⟩ := ContArith.last_arith K.q (K.aa N c) (K.P N a)
      (K.P N b) (K.P N c) (K.s a) (K.s b) (K.s c) (K.sg a) (K.sg b) (K.sg c) (K.ss N a) (K.ss N b)
      (K.ss N c) (K.uu N a (K.aa N b)) (K.uu N b (K.aa N a)) (K.uu N c (K.aa N a))
      (K.uu N a (K.aa N c)) (K.h N a) (K.h N b) (K.U N) hq (by omega)
      (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) uZ
      (by linarith) (by rw [hy, hxq, he, hA0, hSg] at hL; linarith)
      (by rw [hSg] at fa; linarith) (by rw [hSg] at fb; linarith) (by rw [hSg] at fc; linarith)
      sa sb sc (by rw [hxq] at ba; linarith) (by rw [hy] at bb; linarith) ea eb ec
    -- the top offsets
    have hTa : K.TT N a = K.Sq c := by
      have hsub := TT_sub_JJ (K := K) hn (X := b) (Y := a) (Z := c) hab.symm hac hbc hy
      rw [JJ_eq (by omega) hbc hac.symm hab.symm σa0] at hsub
      have : ((K.TT N a).card : ℤ) = (K.Sq c).card := by rw [card_TT, card_Sq, ← hy, hus]
      exact eq_of_subset_of_card_le hsub (by exact_mod_cast this.symm.le)
    have hTb : K.TT N b = K.Sq c := by
      have hsub := TT_sub_JJ (K := K) hn (X := a) (Y := b) (Z := c) hab hbc hac hxq
      rw [JJ_eq (by omega) hac hbc.symm hab σb0] at hsub
      have : ((K.TT N b).card : ℤ) = (K.Sq c).card := by rw [card_TT, card_Sq, ← hxq, hBs]
      exact eq_of_subset_of_card_le hsub (by exact_mod_cast this.symm.le)
    exact hS.ident_AB hab hbc hac hxq hy (by linarith) (by linarith) (by linarith) σa0 σb0 hTa hTb hh
      (by rw [ssa] at hψa; linarith) (by rw [ssb] at hψb; linarith) hAp.symm hPb he

end S5

end BridgePlan.HalfB
