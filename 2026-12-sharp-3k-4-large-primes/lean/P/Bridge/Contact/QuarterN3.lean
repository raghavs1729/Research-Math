import P.Bridge.Contact.Quarter

/-!
# 7.1–7.3, Prop. n3 (paper w6-c7.tex, `m = 2`, `n, l ≥ 3`)

Each component of `W = −C` lies in one closed gap of `Y = B`. In a gap of length `g` the components
of `W` inside, ordered by position, start at least `a` after the gap's left end (cost (a)) and
consecutive ones are more than `b` apart (cost (b)); hence `g ≥ a + w + (c − 1) b` (`chain_len`), and
summing over the gaps gives the paper's cost inequality.
-/

open Set Finset MeasureTheory
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

set_option linter.unusedSectionVars false

/-- **chain lemma**: intervals `[u r, u r + ℓ r]` (`r ∈ F`) with disjoint interiors in `[a₀, g]`,
consecutive ones more than `b` apart, have `g ≥ a₀ + Σ ℓ + (|F| − 1) b`, strictly if `|F| ≥ 2` -/
lemma chain_len {ι : Type*} [DecidableEq ι] (u ℓ : ι → ℝ) (a₀ g b : ℝ) (F : Finset ι)
    (hne : F.Nonempty) (hl : ∀ r ∈ F, 0 ≤ ℓ r) (hlo : ∀ r ∈ F, a₀ ≤ u r) (hhi : ∀ r ∈ F, u r + ℓ r ≤ g)
    (hdis : ∀ r ∈ F, ∀ r' ∈ F, u r < u r' → u r + ℓ r ≤ u r')
    (hinj : ∀ r ∈ F, ∀ r' ∈ F, u r = u r' → r = r')
    (hcons : ∀ r ∈ F, ∀ r' ∈ F, u r < u r' → (∀ r'' ∈ F, ¬ (u r < u r'' ∧ u r'' < u r')) →
      b < u r' - (u r + ℓ r)) :
    a₀ + ∑ r ∈ F, ℓ r + (F.card - 1) * b ≤ g ∧ (2 ≤ F.card → a₀ + ∑ r ∈ F, ℓ r + (F.card - 1) * b < g) := by
  induction' hc : F.card with k ih generalizing F g
  · exact absurd hc (Finset.card_pos.2 hne).ne'
  -- the element of largest position
  obtain ⟨m, hm, hmax⟩ := F.exists_max_image u hne
  by_cases hF : F.card = 1
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hF
    have hmx : m = x := by rw [hx] at hm; simpa using hm
    have hsum1 : ∑ r ∈ F, ℓ r = ℓ m := by rw [hx, Finset.sum_singleton, hmx]
    have hk0 : k = 0 := by omega
    rw [hsum1, hk0]
    have h1 := hlo m hm
    have h2 := hhi m hm
    refine ⟨by push_cast; linarith, fun h => by omega⟩
  set F' := F.erase m
  have hF'ne : F'.Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hm]; omega
  obtain ⟨m', hm', hmax'⟩ := F'.exists_max_image u hF'ne
  have hm'F : m' ∈ F := Finset.mem_of_mem_erase hm'
  have hm'm : m' ≠ m := Finset.ne_of_mem_erase hm'
  have hlt : u m' < u m := lt_of_le_of_ne (hmax m' hm'F) (fun e => hm'm (hinj _ hm'F _ hm e))
  have hgap := hcons m' hm'F m hm hlt (fun r'' hr'' ⟨h1, h2⟩ => by
    have hr''m : r'' ≠ m := fun e => by rw [e] at h2; exact lt_irrefl _ h2
    have := hmax' r'' (Finset.mem_erase.2 ⟨hr''m, hr''⟩)
    linarith)
  have hc' : F'.card = k := by rw [Finset.card_erase_of_mem hm]; omega
  have ih' := ih (u m' + ℓ m') F' hF'ne (fun r hr => hl r (Finset.mem_of_mem_erase hr))
    (fun r hr => hlo r (Finset.mem_of_mem_erase hr))
    (fun r hr => by
      by_cases h : r = m'
      · rw [h]
      · have hrF := Finset.mem_of_mem_erase hr
        have h1 := hmax' r hr
        have h2 : u r < u m' := lt_of_le_of_ne h1 (fun e => h (hinj _ hrF _ hm'F e))
        linarith [hdis r hrF m' hm'F h2, hl m' hm'F])
    (fun r hr r' hr' => hdis r (Finset.mem_of_mem_erase hr) r' (Finset.mem_of_mem_erase hr'))
    (fun r hr r' hr' => hinj r (Finset.mem_of_mem_erase hr) r' (Finset.mem_of_mem_erase hr'))
    (fun r hr r' hr' h1 h2 => hcons r (Finset.mem_of_mem_erase hr) r' (Finset.mem_of_mem_erase hr') h1
      (fun r'' hr'' ⟨h3, h4⟩ => by
        by_cases hr''m : r'' = m
        · rw [hr''m] at h4; linarith [hmax r' (Finset.mem_of_mem_erase hr')]
        · exact h2 r'' (Finset.mem_erase.2 ⟨hr''m, hr''⟩) ⟨h3, h4⟩)) hc'
  have hsum : ∑ r ∈ F, ℓ r = ℓ m + ∑ r ∈ F', ℓ r := (Finset.add_sum_erase F ℓ hm).symm
  have hkc : ((k + 1 : ℕ) : ℝ) - 1 = (F'.card - 1 : ℝ) + 1 := by
    rw [hc']; push_cast; ring
  have hk1 : (1 : ℝ) ≤ F'.card := by exact_mod_cast Finset.card_pos.2 hF'ne
  have hgm := hhi m hm
  rw [hsum, hkc]
  have e : ((F'.card : ℝ) - 1 + 1) * b = (F'.card - 1) * b + b := by ring
  rw [e]
  have i1 := ih'.1
  rw [← hc'] at i1
  constructor
  · linarith
  · intro _; linarith

variable {N : ℝ} [hN : Fact (0 < N)]

/-- an arc avoiding `U`, containing a point of `(p, q)`, with `U` just left of `p` and just right of
`q`, lies in `[p, q]` -/
lemma arc_between {U : Set (AddCircle N)} {σ L p q x ℓ₁ ℓ₂ : ℝ} (hL : 0 ≤ L) (hx1 : p < x)
    (hx2 : x < q) (hℓ1 : 0 < ℓ₁) (hℓ2 : 0 < ℓ₂)
    (hU1 : ∀ z : ℝ, p - ℓ₁ < z → z < p → ((z : ℝ) : AddCircle N) ∈ U)
    (hU2 : ∀ z : ℝ, q < z → z < q + ℓ₂ → ((z : ℝ) : AddCircle N) ∈ U)
    (hmiss : ∀ v ∈ arc N σ L, v ∉ U) (hxin : ((x : ℝ) : AddCircle N) ∈ arc N σ L) : L ≤ q - p := by
  obtain ⟨y, hy, he⟩ := hxin
  set σ' := σ + (x - y)
  have harc : arc N σ' L = arc N σ L := arc_eq_of_coe_eq (by
    rw [AddCircle.coe_add, AddCircle.coe_sub, he, sub_self, add_zero])
  rw [← harc] at hmiss
  have hσ' : σ' = σ + (x - y) := rfl
  have hy1 := hy.1
  have hy2 := hy.2
  have h1 : p ≤ σ' := by
    by_contra h; push_neg at h
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (max σ' (p - ℓ₁) + p) / 2 := ⟨_, rfl⟩
    have hz1 : max σ' (p - ℓ₁) < p := max_lt h (by linarith)
    have m1 := le_max_left σ' (p - ℓ₁)
    have m2 := le_max_right σ' (p - ℓ₁)
    exact hmiss _ ⟨z, ⟨by linarith, by linarith⟩, rfl⟩ (hU1 z (by linarith) (by linarith))
  have h2 : σ' + L ≤ q := by
    by_contra h; push_neg at h
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (min (σ' + L) (q + ℓ₂) + q) / 2 := ⟨_, rfl⟩
    have hz1 : q < min (σ' + L) (q + ℓ₂) := lt_min h (by linarith)
    have m1 := min_le_left (σ' + L) (q + ℓ₂)
    have m2 := min_le_right (σ' + L) (q + ℓ₂)
    exact hmiss _ ⟨z, ⟨by linarith, by linarith⟩, rfl⟩ (hU2 z (by linarith) (by linarith))
  linarith

/-- the data of Prop. n3, normalized: `A = [0, a] ∪ [t, t + b]` -/
structure N3D (N : ℝ) where
  A : Set (AddCircle N)
  Y : Set (AddCircle N)
  W : Set (AddCircle N)
  KY : Set (AddCircle N)
  KW : Set (AddCircle N)
  hN : N = 4
  a : ℝ
  b : ℝ
  t : ℝ
  hb : 0 < b
  hba : b ≤ a
  hab : a + b = 1
  ht1 : a < t
  ht2 : t < N - b
  hA : A = arc N 0 a ∪ arc N t b
  n : ℕ
  l : ℕ
  sY : ℕ → ℝ
  eY : ℕ → ℝ
  sW : ℕ → ℝ
  eW : ℕ → ℝ
  hsY : Sorted N n sY eY
  hsW : Sorted N l sW eW
  hY : Y = sunion N n sY eY
  hW : W = sunion N l sW eW
  lenY : ∑ k : Fin n, (eY k - sY k) = 1
  lenW : ∑ k : Fin l, (eW k - sW k) = 1
  n3 : 3 ≤ n
  l3 : 3 ≤ l
  R1 : A + Y = (interior W)ᶜ
  R2 : W - A = (interior Y)ᶜ
  KYA : KY + A ⊆ (interior W)ᶜ
  KWA : KW - A ⊆ (interior Y)ᶜ
  pair : ∀ σ τ ℓ₁ ℓ₂ : ℝ, ℓ₁ + ℓ₂ < N → ¬ (KY ⊆ arc N σ ℓ₁ ∧ KW ⊆ arc N τ ℓ₂)
  aper : ∀ s : AddCircle N, s +ᵥ W = W → s = 0
  aperY : ∀ s : AddCircle N, s +ᵥ Y = Y → s = 0

/-- the right neighbourhood of a gap's right end lies in the next open arc -/
lemma next_interior {m : ℕ} {s e : ℕ → ℝ} (h : Sorted N m s e) {k : ℕ} (hk : k < m) :
    ∃ δ > 0, ∀ z : ℝ, snext N m s k < z → z < snext N m s k + δ →
      ((z : ℝ) : AddCircle N) ∈ sounion N m s e := by
  unfold snext
  split_ifs with hk1
  · refine ⟨e (k + 1) - s (k + 1), by linarith [h.lt_se (k + 1) hk1], fun z h1 h2 => ?_⟩
    exact mem_iUnion.2 ⟨⟨k + 1, hk1⟩, by rw [oarc_sub]; exact ⟨z, ⟨h1, by linarith⟩, rfl⟩⟩
  · have h0 : 0 < m := h.pos
    refine ⟨e 0 - s 0, by linarith [h.lt_se 0 h0], fun z h1 h2 => ?_⟩
    refine mem_iUnion.2 ⟨⟨0, h0⟩, ?_⟩
    rw [oarc_sub]
    refine ⟨z - N, ⟨by simp; linarith, by simp; linarith⟩, ?_⟩
    rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]

lemma comp_interior {m : ℕ} {s e : ℕ → ℝ} {k : ℕ} (hk : k < m) {z : ℝ} (h1 : s k < z) (h2 : z < e k) :
    ((z : ℝ) : AddCircle N) ∈ sounion N m s e :=
  mem_iUnion.2 ⟨⟨k, hk⟩, by rw [oarc_sub]; exact ⟨z, ⟨h1, h2⟩, rfl⟩⟩

namespace N3D

variable (D : N3D N)

lemma Y_not_intW : ∀ y ∈ D.Y, y ∉ interior D.W := fun y hy h => by
  have : y ∈ D.A + D.Y := ⟨0, by rw [D.hA]; exact Or.inl (mem_arc_self 0 _ (by linarith [D.hb, D.hba])),
    y, hy, zero_add y⟩
  rw [D.R1] at this; exact this h

lemma W_not_intY : ∀ w ∈ D.W, w ∉ interior D.Y := fun w hw h => by
  have : w ∈ D.W - D.A := ⟨w, hw, 0, by rw [D.hA]; exact Or.inl (mem_arc_self 0 _ (by linarith [D.hb, D.hba])),
    sub_zero w⟩
  rw [D.R2] at this; exact this h

/-- the closed gaps of `Y` -/
noncomputable def g (q : Fin D.n) : ℝ := snext N D.n D.sY q - D.eY q

lemma g_pos (q : Fin D.n) : 0 < D.g q := by
  simp only [g]; linarith [D.hsY.e_lt_snext q.2]

lemma sum_g : ∑ q, D.g q = 3 := by
  simp only [g]; rw [D.hsY.sum_gaps, D.lenY, D.hN]; norm_num

lemma intY : interior D.Y = sounion N D.n D.sY D.eY := by rw [D.hY, D.hsY.interior_sunion]
lemma intW : interior D.W = sounion N D.l D.sW D.eW := by rw [D.hW, D.hsW.interior_sunion]

lemma compl_intY : (interior D.Y)ᶜ = ⋃ q : Fin D.n, arc N (D.eY q) (D.g q) := by
  rw [D.intY, D.hsY.compl_sounion]; rfl

lemma gaps_dis : Pairwise fun q r : Fin D.n => Disjoint (arc N (D.eY q) (D.g q)) (arc N (D.eY r) (D.g r)) :=
  D.hsY.gaps_sorted.disjoint_arcs

/-- every closed gap of `Y` is longer than `b` -/
lemma b_lt_g (q : Fin D.n) : D.b < D.g q := by
  have hN4 := D.hN
  have hg := D.g_pos q
  set x := D.eY q + D.g q / 2
  have hx : ((x : ℝ) : AddCircle N) ∈ D.W - D.A := by
    rw [D.R2, D.compl_intY]
    exact mem_iUnion.2 ⟨q, ⟨x, ⟨by simp only [x]; linarith, by simp only [x]; linarith⟩, rfl⟩⟩
  obtain ⟨w, hw, a', ha', hxe⟩ := hx
  rw [D.hW] at hw
  obtain ⟨r, hr⟩ := mem_iUnion.1 hw
  have hlr : 0 < D.eW r - D.sW r := by linarith [D.hsW.lt_se r r.2]
  -- the cell `W_r − A'`
  obtain ⟨σc, ℓc, hℓc, hac, hAc⟩ : ∃ σc ℓc : ℝ, D.b ≤ ℓc ∧ a' ∈ arc N σc ℓc ∧ arc N σc ℓc ⊆ D.A := by
    rw [D.hA] at ha'
    rcases ha' with h | h
    · exact ⟨0, D.a, D.hba, h, D.hA ▸ subset_union_left⟩
    · exact ⟨D.t, D.b, le_rfl, h, D.hA ▸ subset_union_right⟩
  have hWr : arc N (D.sW r) (D.eW r - D.sW r) ⊆ D.W := by
    rw [D.hW]; exact subset_iUnion (fun k : Fin D.l => arc N (D.sW k) (D.eW k - D.sW k)) r
  have hsplit : arc N (D.sW r + -(σc + ℓc)) ((D.eW r - D.sW r) + ℓc) =
      arc N (D.sW r) (D.eW r - D.sW r) + -(arc N σc ℓc) := by
    rw [neg_arc, arc_add_arc hlr.le (by linarith [D.hb])]
  have hcell : arc N (D.sW r + -(σc + ℓc)) ((D.eW r - D.sW r) + ℓc) ⊆ (interior D.Y)ᶜ := by
    rw [← D.R2, hsplit]
    rintro _ ⟨w', hw', na, hna, rfl⟩
    exact ⟨w', hWr hw', -na, hAc (by simpa using hna), by show w' - -na = w' + na; rw [sub_neg_eq_add]⟩
  have hxcell : ((x : ℝ) : AddCircle N) ∈ arc N (D.sW r + -(σc + ℓc)) ((D.eW r - D.sW r) + ℓc) := by
    rw [hsplit, ← hxe]
    exact ⟨w, hr, -a', by simpa using hac, by show w + -a' = w - a'; rw [sub_eq_add_neg]⟩
  obtain ⟨δ, hδ, hδ'⟩ := next_interior D.hsY q.2
  have := arc_between (U := interior D.Y) (by linarith [D.hb]) (show D.eY q < x by simp only [x]; linarith)
    (show x < snext N D.n D.sY q by simp only [x, g] at *; linarith)
    (show 0 < D.eY q - D.sY q by linarith [D.hsY.lt_se q q.2]) hδ
    (fun z h1 h2 => by rw [D.intY]; exact comp_interior q.2 (by linarith) h2)
    (fun z h1 h2 => by rw [D.intY]; exact hδ' z h1 h2) (fun v hv h => hcell hv h) hxcell
  simp only [g] at hg ⊢
  linarith

end N3D

namespace N3D

variable (D : N3D N)

lemma g_le (q : Fin D.n) : D.g q ≤ 3 := by
  rw [← D.sum_g]; exact Finset.single_le_sum (fun q _ => (D.g_pos q).le) (Finset.mem_univ q)

lemma lW_pos (r : Fin D.l) : 0 < D.eW r - D.sW r := by linarith [D.hsW.lt_se r r.2]

lemma Wr_sub (r : Fin D.l) : arc N (D.sW r) (D.eW r - D.sW r) ⊆ D.W := by
  rw [D.hW]; exact subset_iUnion (fun k : Fin D.l => arc N (D.sW k) (D.eW k - D.sW k)) r

lemma Wr_gap (r : Fin D.l) : ∃ q : Fin D.n, arc N (D.sW r) (D.eW r - D.sW r) ⊆ arc N (D.eY q) (D.g q) :=
  subset_one_of_preconnected (isPreconnected_arc _ _) ⟨_, mem_arc_self _ _ (D.lW_pos r).le⟩ _
    (fun q => isClosed_arc _ _) D.gaps_dis (by
      rw [← D.compl_intY]; exact fun w hw => D.W_not_intY w (D.Wr_sub r hw))

/-- the gap of a component of `W` -/
noncomputable def gp (r : Fin D.l) : Fin D.n := (D.Wr_gap r).choose

lemma gp_spec (r : Fin D.l) : arc N (D.sW r) (D.eW r - D.sW r) ⊆ arc N (D.eY (D.gp r)) (D.g (D.gp r)) :=
  (D.Wr_gap r).choose_spec

lemma ofs_ex (r : Fin D.l) : ∃ u : ℝ, 0 ≤ u ∧ u ≤ D.g (D.gp r) - (D.eW r - D.sW r) ∧
    ((D.sW r : ℝ) : AddCircle N) = ((D.eY (D.gp r) + u : ℝ) : AddCircle N) := by
  obtain ⟨y, hy, he⟩ := start_mem_of_subset hN.out (D.lW_pos r).le
    (by have := D.hN; linarith [D.g_le (D.gp r)]) (D.gp_spec r)
  exact ⟨y - D.eY (D.gp r), by linarith [hy.1], by linarith [hy.2], by rw [← he]; congr 1; ring⟩

/-- the position of a component of `W` in its gap -/
noncomputable def ofs (r : Fin D.l) : ℝ := (D.ofs_ex r).choose

lemma ofs_spec (r : Fin D.l) : 0 ≤ D.ofs r ∧ D.ofs r ≤ D.g (D.gp r) - (D.eW r - D.sW r) ∧
    ((D.sW r : ℝ) : AddCircle N) = ((D.eY (D.gp r) + D.ofs r : ℝ) : AddCircle N) :=
  (D.ofs_ex r).choose_spec

lemma Wr_eq (r : Fin D.l) :
    arc N (D.sW r) (D.eW r - D.sW r) = arc N (D.eY (D.gp r) + D.ofs r) (D.eW r - D.sW r) :=
  arc_eq_of_coe_eq (D.ofs_spec r).2.2

/-- interior points of a component of `W` in gap coordinates -/
lemma intW_of (r : Fin D.l) {z : ℝ} (h1 : D.eY (D.gp r) + D.ofs r < z)
    (h2 : z < D.eY (D.gp r) + D.ofs r + (D.eW r - D.sW r)) : ((z : ℝ) : AddCircle N) ∈ interior D.W := by
  rw [D.intW]
  have := comp_interior (N := N) (s := D.sW) (e := D.eW) r.2
    (z := D.sW r + (z - (D.eY (D.gp r) + D.ofs r))) (by linarith) (by linarith)
  convert this using 1
  rw [AddCircle.coe_add, (D.ofs_spec r).2.2, ← AddCircle.coe_add]; congr 1; ring

/-- two components of `W` in the same gap: their positions are disjoint intervals -/
lemma ofs_dis {r r' : Fin D.l} (hrr : r ≠ r') (hg : D.gp r = D.gp r') (hlt : D.ofs r ≤ D.ofs r') :
    D.ofs r + (D.eW r - D.sW r) < D.ofs r' := by
  by_contra h; push_neg at h
  have m1 : ((D.eY (D.gp r') + D.ofs r' : ℝ) : AddCircle N) ∈ arc N (D.sW r') (D.eW r' - D.sW r') := by
    rw [D.Wr_eq]; exact mem_arc_self _ _ (D.lW_pos r').le
  have m2 : ((D.eY (D.gp r') + D.ofs r' : ℝ) : AddCircle N) ∈ arc N (D.sW r) (D.eW r - D.sW r) := by
    rw [D.Wr_eq, hg]; exact coe_mem_arc_of 0 (by simp; linarith) (by simp; linarith)
  exact Set.disjoint_left.1 (D.hsW.disjoint_arcs hrr) m2 m1

/-- **cost (a)**: a component of `W` starts at least `a` after the left end of its gap -/
lemma a_le_ofs (r : Fin D.l) : D.a ≤ D.ofs r := by
  by_contra h; push_neg at h
  set E := D.eY (D.gp r)
  set z := E + (D.ofs r + min D.a (D.ofs r + (D.eW r - D.sW r))) / 2
  have hm1 := min_le_left D.a (D.ofs r + (D.eW r - D.sW r))
  have hm2 : D.ofs r < min D.a (D.ofs r + (D.eW r - D.sW r)) := lt_min h (by linarith [D.lW_pos r])
  have hm3 := min_le_right D.a (D.ofs r + (D.eW r - D.sW r))
  have hint := D.intW_of r (z := z) (by simp only [z, E]; linarith) (by simp only [z, E]; linarith)
  have hE : ((E : ℝ) : AddCircle N) ∈ D.Y := by
    rw [D.hY]
    exact mem_iUnion.2 ⟨D.gp r, ⟨E, ⟨by simp only [E]; linarith [D.hsY.lt_se (D.gp r) (D.gp r).2],
      by simp only [E]; linarith⟩, rfl⟩⟩
  have hz : ((z : ℝ) : AddCircle N) ∈ D.A + D.Y := by
    refine ⟨((z - E : ℝ) : AddCircle N), ?_, _, hE, ?_⟩
    swap
    · show ((z - E : ℝ) : AddCircle N) + ((E : ℝ) : AddCircle N) = _
      rw [← AddCircle.coe_add]; congr 1; ring
    rw [D.hA]
    exact Or.inl (coe_mem_arc_of 0 (by simp only [z]; push_cast; linarith [(D.ofs_spec r).1])
      (by simp only [z]; push_cast; linarith))
  rw [D.R1] at hz
  exact hz hint

end N3D

namespace N3D

variable (D : N3D N)

/-- a point of `A + Y` lies in a cell `A' + Y'` of length more than `b`, inside `A + Y` -/
lemma cell_AY {v : AddCircle N} (hv : v ∈ D.A + D.Y) : ∃ σ L : ℝ, D.b < L ∧ v ∈ arc N σ L ∧
    arc N σ L ⊆ D.A + D.Y := by
  obtain ⟨a', ha', y', hy', rfl⟩ := hv
  obtain ⟨σc, ℓc, hℓc, hac, hAc⟩ : ∃ σc ℓc : ℝ, D.b ≤ ℓc ∧ a' ∈ arc N σc ℓc ∧ arc N σc ℓc ⊆ D.A := by
    rw [D.hA] at ha'
    rcases ha' with h | h
    · exact ⟨0, D.a, D.hba, h, D.hA ▸ subset_union_left⟩
    · exact ⟨D.t, D.b, le_rfl, h, D.hA ▸ subset_union_right⟩
  rw [D.hY] at hy'
  obtain ⟨k, hk⟩ := mem_iUnion.1 hy'
  have hlk : 0 < D.eY k - D.sY k := by linarith [D.hsY.lt_se k k.2]
  refine ⟨σc + D.sY k, ℓc + (D.eY k - D.sY k), by linarith, ?_, ?_⟩
  · rw [← arc_add_arc (by linarith [D.hb]) hlk.le]; exact Set.add_mem_add hac hk
  · rw [← arc_add_arc (by linarith [D.hb]) hlk.le]
    refine Set.add_subset_add hAc ?_
    rw [D.hY]; exact subset_iUnion (fun k : Fin D.n => arc N (D.sY k) (D.eY k - D.sY k)) k

/-- **cost (b)**: consecutive components of `W` in a gap are more than `b` apart -/
lemma sep_b {r r' : Fin D.l} (hg : D.gp r = D.gp r') (hlt : D.ofs r < D.ofs r')
    (hcons : ∀ r'', D.gp r'' = D.gp r → ¬ (D.ofs r < D.ofs r'' ∧ D.ofs r'' < D.ofs r')) :
    D.b < D.ofs r' - (D.ofs r + (D.eW r - D.sW r)) := by
  have hN4 := D.hN
  have hrr : r ≠ r' := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
  have hp := D.ofs_dis hrr hg hlt.le
  have hgle := D.g_le (D.gp r)
  have hr'1 := (D.ofs_spec r').2.1
  rw [← hg] at hr'1
  have hr1 := (D.ofs_spec r).1
  have lr := D.lW_pos r
  have lr' := D.lW_pos r'
  obtain ⟨E, hE⟩ : ∃ E, E = D.eY (D.gp r) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = E + ((D.ofs r + (D.eW r - D.sW r)) + D.ofs r') / 2 := ⟨_, rfl⟩
  have hx_notW : ((x : ℝ) : AddCircle N) ∉ D.W := by
    intro hxW
    rw [D.hW] at hxW
    obtain ⟨r'', hr''⟩ := mem_iUnion.1 hxW
    have hxgap : ((x : ℝ) : AddCircle N) ∈ arc N (D.eY (D.gp r)) (D.g (D.gp r)) :=
      ⟨x, ⟨by rw [hx, hE]; linarith, by rw [hx, hE]; linarith⟩, rfl⟩
    have hg'' : D.gp r'' = D.gp r := by
      by_contra hne
      exact Set.disjoint_left.1 (D.gaps_dis hne) (D.gp_spec r'' hr'') hxgap
    rw [D.Wr_eq, hg''] at hr''
    obtain ⟨y, hy, hye⟩ := hr''
    have hr''1 := (D.ofs_spec r'').2.1
    rw [hg''] at hr''1
    have hr''0 := (D.ofs_spec r'').1
    have lr'' := D.lW_pos r''
    have hy1 := hy.1
    have hy2 := hy.2
    have hyx : y = x := eq_of_coe_eq hN.out hye (by
      rw [abs_lt]; constructor <;> rw [hx] <;> rw [hE] at * <;> linarith)
    rw [hE] at hx
    have hne1 : r'' ≠ r := fun e => by rw [e] at hy2; linarith
    have hne2 : r'' ≠ r' := fun e => by rw [e] at hy1; linarith
    have o1 : D.ofs r < D.ofs r'' := by
      by_contra h; push_neg at h
      have hd := D.ofs_dis hne1 hg'' h
      linarith
    have o2 : D.ofs r'' < D.ofs r' := by
      by_contra h; push_neg at h
      have hd := D.ofs_dis hne2.symm (hg''.trans hg).symm h
      linarith
    exact hcons r'' hg'' ⟨o1, o2⟩
  have hx_AY : ((x : ℝ) : AddCircle N) ∈ D.A + D.Y := by
    rw [D.R1]; exact fun h => hx_notW (interior_subset h)
  obtain ⟨σ, L, hL, hxL, hLsub⟩ := D.cell_AY hx_AY
  have := arc_between (U := interior D.W) (σ := σ) (L := L) (p := E + D.ofs r + (D.eW r - D.sW r))
    (q := E + D.ofs r') (x := x) (ℓ₁ := D.eW r - D.sW r) (ℓ₂ := D.eW r' - D.sW r') (by linarith [D.hb])
    (by rw [hx]; linarith) (by rw [hx]; linarith) lr lr'
    (fun z h1 h2 => D.intW_of r (by rw [hE] at h1; linarith) (by rw [hE] at h2; linarith))
    (fun z h1 h2 => D.intW_of r' (by rw [← hg]; rw [hE] at h1; linarith)
      (by rw [← hg]; rw [hE] at h2; linarith))
    (fun v hv h => by have := hLsub hv; rw [D.R1] at this; exact this h) hxL
  linarith

end N3D

namespace N3D

variable (D : N3D N)

open Classical in
/-- the components of `W` in the gap `q` -/
noncomputable def Fq (q : Fin D.n) : Finset (Fin D.l) := univ.filter fun r => D.gp r = q

lemma mem_Fq {q : Fin D.n} {r : Fin D.l} : r ∈ D.Fq q ↔ D.gp r = q := by simp [Fq]

/-- **the chain bound in one gap** -/
lemma gap_chain (q : Fin D.n) (hne : (D.Fq q).Nonempty) :
    D.a + ∑ r ∈ D.Fq q, (D.eW r - D.sW r) + ((D.Fq q).card - 1) * D.b ≤ D.g q ∧
    (2 ≤ (D.Fq q).card → D.a + ∑ r ∈ D.Fq q, (D.eW r - D.sW r) + ((D.Fq q).card - 1) * D.b < D.g q) := by
  classical
  have inj : ∀ r ∈ D.Fq q, ∀ r' ∈ D.Fq q, D.ofs r = D.ofs r' → r = r' := by
    intro r hr r' hr' he
    by_contra hne'
    have := D.ofs_dis hne' ((D.mem_Fq.1 hr).trans (D.mem_Fq.1 hr').symm) he.le
    linarith [D.lW_pos r]
  exact chain_len D.ofs (fun r => D.eW r - D.sW r) D.a (D.g q) D.b (D.Fq q) hne
    (fun r _ => (D.lW_pos r).le) (fun r _ => D.a_le_ofs r)
    (fun r hr => by have := (D.ofs_spec r).2.1; rw [D.mem_Fq.1 hr] at this; linarith)
    (fun r hr r' hr' h => by
      have hne' : r ≠ r' := fun e => by rw [e] at h; exact lt_irrefl _ h
      exact (D.ofs_dis hne' ((D.mem_Fq.1 hr).trans (D.mem_Fq.1 hr').symm) h.le).le)
    inj
    (fun r hr r' hr' h hc => D.sep_b ((D.mem_Fq.1 hr).trans (D.mem_Fq.1 hr').symm) h
      (fun r'' hr'' => hc r'' (D.mem_Fq.2 (hr''.trans (D.mem_Fq.1 hr)))))

open Classical in
/-- the gaps containing a component of `W` -/
noncomputable def Jset : Finset (Fin D.n) := univ.filter fun q => (D.Fq q).Nonempty

/-- the number `j` of gaps of `Y` that contain a component of `W` -/
noncomputable def j : ℕ := D.Jset.card

lemma sum_card_Fq : ∑ q, (D.Fq q).card = D.l := by
  classical
  have := Finset.card_eq_sum_card_fiberwise (f := D.gp) (s := univ) (t := univ) (fun _ _ => mem_univ _)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this.symm

lemma sum_len_Fq : ∑ q, ∑ r ∈ D.Fq q, (D.eW r - D.sW r) = 1 := by
  classical
  rw [← D.lenW]
  exact Finset.sum_fiberwise univ D.gp (fun r => D.eW r - D.sW r)

lemma j_le_n : D.j ≤ D.n := by
  unfold j Jset
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma j_le_l : D.j ≤ D.l := by
  classical
  rw [← D.sum_card_Fq, j, Jset, Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_le_sum fun q _ => by split_ifs with h; exacts [Finset.card_pos.2 h, Nat.zero_le _]

lemma one_le_j : 1 ≤ D.j := by
  classical
  have hl : 0 < D.l := by have := D.l3; omega
  exact Finset.card_pos.2 ⟨D.gp ⟨0, hl⟩, Finset.mem_filter.2 ⟨mem_univ _, ⟨⟨0, hl⟩, D.mem_Fq.2 rfl⟩⟩⟩

/-- **the cost inequality** `2 ≥ j a + (n + l − 2j) b`, strict if `n + l > 2j` -/
theorem cost : (D.j : ℝ) * D.a + ((D.n : ℝ) + D.l - 2 * D.j) * D.b ≤ 2 ∧
    (2 * D.j < D.n + D.l → (D.j : ℝ) * D.a + ((D.n : ℝ) + D.l - 2 * D.j) * D.b < 2) := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin D.n))
    (fun q => (D.Fq q).Nonempty) D.g
  rw [D.sum_g] at hsplit
  set J := D.Jset
  have hJ : univ.filter (fun q => (D.Fq q).Nonempty) = J := rfl
  rw [hJ] at hsplit
  set f : Fin D.n → ℝ := fun q => D.a + ∑ r ∈ D.Fq q, (D.eW r - D.sW r) + ((D.Fq q).card - 1) * D.b
  have h1 : ∑ q ∈ J, f q ≤ ∑ q ∈ J, D.g q := Finset.sum_le_sum fun q hq =>
    (D.gap_chain q (by simpa [J, Jset] using hq)).1
  have h2 : ∑ q ∈ univ.filter (fun q => ¬ (D.Fq q).Nonempty), D.b ≤
      ∑ q ∈ univ.filter (fun q => ¬ (D.Fq q).Nonempty), D.g q :=
    Finset.sum_le_sum fun q _ => (D.b_lt_g q).le
  -- the sums over `J`
  have hw : ∑ q ∈ J, ∑ r ∈ D.Fq q, (D.eW r - D.sW r) = 1 := by
    rw [← D.sum_len_Fq, ← Finset.sum_filter_add_sum_filter_not univ (fun q => (D.Fq q).Nonempty), hJ]
    rw [Finset.sum_eq_zero (s := univ.filter fun q => ¬ (D.Fq q).Nonempty) (fun q hq => by
      simp only [Finset.mem_filter, Finset.not_nonempty_iff_eq_empty] at hq; rw [hq.2]; simp), add_zero]
  have hc : ∑ q ∈ J, ((D.Fq q).card : ℝ) = D.l := by
    have := D.sum_card_Fq
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun q => (D.Fq q).Nonempty), hJ] at this
    rw [Finset.sum_eq_zero (s := univ.filter fun q => ¬ (D.Fq q).Nonempty) (fun q hq => by
      simp only [Finset.mem_filter, Finset.not_nonempty_iff_eq_empty] at hq; rw [hq.2]; simp),
      add_zero] at this
    exact_mod_cast this
  have hcardJ : (univ.filter (fun q : Fin D.n => ¬ (D.Fq q).Nonempty)).card = D.n - D.j := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin D.n)))
      (fun q => (D.Fq q).Nonempty)
    rw [Finset.card_univ, Fintype.card_fin] at this
    have hj : (univ.filter fun q => (D.Fq q).Nonempty).card = D.j := rfl
    omega
  have hfJ : ∑ q ∈ J, f q = D.j * D.a + 1 + (D.l - D.j) * D.b := by
    simp only [f]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hw, ← Finset.sum_mul, Finset.sum_sub_distrib,
      hc, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    simp only [J, j]
  have hbJ : ∑ q ∈ univ.filter (fun q => ¬ (D.Fq q).Nonempty), D.b = (D.n - D.j) * D.b := by
    rw [Finset.sum_const, hcardJ, nsmul_eq_mul, Nat.cast_sub D.j_le_n]
  rw [hfJ] at h1
  rw [hbJ] at h2
  refine ⟨by linarith, fun hlt => ?_⟩
  rcases lt_or_eq_of_le D.j_le_n with hn | hn
  · -- an empty gap
    have hne : (univ.filter (fun q : Fin D.n => ¬ (D.Fq q).Nonempty)).Nonempty := by
      rw [← Finset.card_pos, hcardJ]; omega
    have h2' : ∑ q ∈ univ.filter (fun q => ¬ (D.Fq q).Nonempty), D.b <
        ∑ q ∈ univ.filter (fun q => ¬ (D.Fq q).Nonempty), D.g q :=
      Finset.sum_lt_sum_of_nonempty hne fun q _ => D.b_lt_g q
    rw [hbJ] at h2'
    linarith
  · -- a gap with two components
    have hl : D.j < D.l := by omega
    obtain ⟨q, hq, hq2⟩ : ∃ q ∈ J, 2 ≤ (D.Fq q).card := by
      by_contra hno; push_neg at hno
      have : ∑ q ∈ J, ((D.Fq q).card : ℝ) ≤ ∑ q ∈ J, (1 : ℝ) :=
        Finset.sum_le_sum fun q hq => by exact_mod_cast Nat.lt_succ_iff.1 (hno q hq)
      rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one] at this
      have : (D.l : ℝ) ≤ D.j := this
      have : D.l ≤ D.j := by exact_mod_cast this
      omega
    have h1' : ∑ q ∈ J, f q < ∑ q ∈ J, D.g q := Finset.sum_lt_sum
      (fun q hq => (D.gap_chain q (by simpa [J, Jset] using hq)).1)
      ⟨q, hq, (D.gap_chain q (by simpa [J, Jset] using hq)).2 hq2⟩
    rw [hfJ] at h1'
    linarith

end N3D

namespace N3D

variable (D : N3D N)

/-- **Prop. n3, `j = 2`** -/
lemma j_ne_two : D.j ≠ 2 := by
  intro hj
  have hn := D.n3
  have hl := D.l3
  have h := D.cost.2 (by omega)
  rw [hj] at h
  push_cast at h
  have h6 : (6 : ℝ) ≤ D.n + D.l := by exact_mod_cast (by omega : 6 ≤ D.n + D.l)
  have : 2 * D.b ≤ ((D.n : ℝ) + D.l - 2 * 2) * D.b := by nlinarith [D.hb]
  linarith [D.hab]

/-- `j ≥ 4` forces `a = b = 1/2` -/
lemma j4_shape (hj : 4 ≤ D.j) : D.a = 1 / 2 ∧ D.b = 1 / 2 := by
  have h1 := D.cost.1
  have hjn : (D.j : ℝ) ≤ D.n := by exact_mod_cast D.j_le_n
  have hjl : (D.j : ℝ) ≤ D.l := by exact_mod_cast D.j_le_l
  have hj4 : (4 : ℝ) ≤ D.j := by exact_mod_cast hj
  have e1 : 0 ≤ ((D.n : ℝ) + D.l - 2 * D.j) * D.b := mul_nonneg (by linarith) D.hb.le
  have e2 : 4 * D.a ≤ D.j * D.a := by nlinarith [D.hb, D.hba]
  constructor <;> linarith [D.hab, D.hba]

/-- a closed subset of full volume of a set contained in the closure of its interior is that set -/
lemma eq_of_closed_sub {E F : Set (AddCircle N)} (hF : IsClosed F) (hFE : F ⊆ E)
    (hE : E ⊆ closure (interior E)) (hv : volume E ≤ volume F) (hfin : volume F ≠ ⊤) : F = E := by
  refine hFE.antisymm (hE.trans (closure_minimal ?_ hF))
  intro x hx
  by_contra hxF
  have hU : IsOpen (interior E \ F) := isOpen_interior.sdiff hF
  have hpos : 0 < volume (interior E \ F) := hU.measure_pos volume ⟨x, hx, hxF⟩
  have h0 : volume (E \ F) = 0 := by
    rw [measure_diff hFE hF.measurableSet.nullMeasurableSet hfin]; exact tsub_eq_zero_of_le hv
  exact hpos.ne' (measure_mono_null (diff_subset_diff_left interior_subset) h0)

lemma W_closed : IsClosed D.W := by
  rw [D.hW, sunion]; exact isClosed_iUnion_of_finite fun k => isClosed_arc _ _

lemma E_sub : (interior D.W)ᶜ ⊆ closure (interior (interior D.W)ᶜ) := by
  rw [← closure_compl]
  exact closure_mono (interior_maximal subset_closure D.W_closed.isOpen_compl)

lemma vol_E : volume ((interior D.W)ᶜ) = ENNReal.ofReal 3 := by
  rw [measure_compl isOpen_interior.measurableSet (measure_ne_top _ _), AddCircle.measure_univ,
    D.intW, D.hsW.volume_sounion, D.lenW, D.hN, ← ENNReal.ofReal_sub _ zero_le_one]
  norm_num

/-- **Prop. n3, `j ≥ 4`** (uses that `W` has no nonzero period) -/
lemma j_lt_four : D.j < 4 := by
  by_contra hj4; push_neg at hj4
  obtain ⟨ha, hb⟩ := D.j4_shape hj4
  have hN4 := D.hN
  -- `Y + [0, a]` is a sorted union of arcs of total length `3`
  set e' : ℕ → ℝ := fun k => D.eY k + D.a
  have hs' : Sorted N D.n D.sY e' := by
    refine ⟨D.hsY.pos, fun k hk => by simp only [e']; linarith [D.hsY.lt_se k hk], fun k hk => ?_, ?_⟩
    · have := D.b_lt_g ⟨k, by omega⟩
      simp only [g, snext, show k + 1 < D.n from hk, if_true] at this
      simp only [e']; linarith
    · have := D.b_lt_g ⟨D.n - 1, by have := D.hsY.pos; omega⟩
      simp only [g, snext, show ¬ (D.n - 1 + 1 < D.n) by omega, if_false] at this
      simp only [e']; linarith
  have hF : D.Y + arc N 0 D.a = sunion N D.n D.sY e' := by
    rw [D.hY, sunion, sunion, iUnion_add]
    refine iUnion_congr fun k => ?_
    rw [arc_add_arc (by linarith [D.hsY.lt_se k k.2]) (by linarith), add_zero]
    congr 1; simp only [e']; ring
  have hvF : volume (D.Y + arc N 0 D.a) = ENNReal.ofReal 3 := by
    rw [hF, hs'.volume_sunion]
    congr 1
    simp only [e', add_sub_right_comm, Finset.sum_add_distrib, D.lenY, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : D.n = 4 := le_antisymm (by
      have h1 := D.cost.1
      have hjn : (D.j : ℝ) ≤ D.n := by exact_mod_cast D.j_le_n
      have hjl : (D.j : ℝ) ≤ D.l := by exact_mod_cast D.j_le_l
      have hj4' : (4 : ℝ) ≤ D.j := by exact_mod_cast hj4
      rw [ha, hb] at h1
      have : (D.n : ℝ) ≤ 4 := by linarith
      exact_mod_cast this) (le_trans hj4 D.j_le_n)
    rw [this, ha]; norm_num
  have hFc : IsClosed (D.Y + arc N 0 D.a) := by
    rw [hF, sunion]; exact isClosed_iUnion_of_finite fun k => isClosed_arc _ _
  have hA0 : arc N 0 D.a ⊆ D.A := D.hA ▸ subset_union_left
  have hFE : D.Y + arc N 0 D.a ⊆ (interior D.W)ᶜ := by
    rw [← D.R1, add_comm]; exact Set.add_subset_add_right hA0
  have hEq := eq_of_closed_sub hFc hFE D.E_sub (by rw [D.vol_E, hvF]) (by rw [hvF]; simp)
  -- the translate by `t`
  set τ : AddCircle N := ((D.t : ℝ) : AddCircle N)
  have hτE : τ +ᵥ (interior D.W)ᶜ ⊆ (interior D.W)ᶜ := by
    intro x hx
    rw [← hEq] at hx
    obtain ⟨_, ⟨y, hy, u, hu, rfl⟩, rfl⟩ := hx
    rw [← D.R1]
    obtain ⟨v, hv, rfl⟩ := hu
    refine ⟨((D.t + v : ℝ) : AddCircle N), D.hA ▸ Or.inr ⟨D.t + v, ⟨by linarith [hv.1],
      by linarith [hv.2]⟩, rfl⟩, y, hy, ?_⟩
    show ((D.t + v : ℝ) : AddCircle N) + y = τ + (y + (v : AddCircle N))
    rw [AddCircle.coe_add]; abel
  have hτ : τ +ᵥ (interior D.W)ᶜ = (interior D.W)ᶜ := by
    refine eq_of_closed_sub (isOpen_interior.isClosed_compl.vadd τ) hτE D.E_sub ?_ ?_
    · rw [measure_vadd]
    · rw [measure_vadd, D.vol_E]; simp
  have hτW : τ +ᵥ D.W = D.W := by
    have hint : τ +ᵥ interior D.W = interior D.W := by
      rw [vadd_set_compl] at hτ; exact compl_injective hτ
    have hcl : closure (interior D.W) = D.W := by rw [D.intW, closure_sounion D.hsW, D.hW]
    rw [← hcl, ← closure_vadd, hint]
  have h0 := D.aper τ hτW
  have := eq_of_coe_eq hN.out (show ((D.t : ℝ) : AddCircle N) = ((0 : ℝ) : AddCircle N) by
    rw [AddCircle.coe_zero]; exact h0) (by
      rw [sub_zero, abs_lt]; constructor <;> linarith [D.ht1, D.ht2, D.hb, D.hba])
  linarith [D.ht1, D.hb, D.hba]

end N3D

namespace N3D

variable (D : N3D N)

/-- the closed gaps of `W` -/
noncomputable def gW (r : Fin D.l) : ℝ := snext N D.l D.sW r - D.eW r

lemma gW_pos (r : Fin D.l) : 0 < D.gW r := by
  simp only [gW]; linarith [D.hsW.e_lt_snext r.2]

lemma sum_gW : ∑ r, D.gW r = 3 := by
  simp only [gW]; rw [D.hsW.sum_gaps, D.lenW, D.hN]; norm_num

lemma gW_le (r : Fin D.l) : D.gW r ≤ 3 := by
  rw [← D.sum_gW]; exact Finset.single_le_sum (fun r _ => (D.gW_pos r).le) (Finset.mem_univ r)

lemma compl_intW : (interior D.W)ᶜ = ⋃ r : Fin D.l, arc N (D.eW r) (D.gW r) := by
  rw [D.intW, D.hsW.compl_sounion]; rfl

lemma gapsW_dis : Pairwise fun q r : Fin D.l =>
    Disjoint (arc N (D.eW q) (D.gW q)) (arc N (D.eW r) (D.gW r)) :=
  D.hsW.gaps_sorted.disjoint_arcs

/-- every closed gap of `W` is longer than `b` -/
lemma b_lt_gW (r : Fin D.l) : D.b < D.gW r := by
  have hN4 := D.hN
  have hg := D.gW_pos r
  set x := D.eW r + D.gW r / 2
  have hx : ((x : ℝ) : AddCircle N) ∈ D.A + D.Y := by
    rw [D.R1, D.compl_intW]
    exact mem_iUnion.2 ⟨r, ⟨x, ⟨by simp only [x]; linarith, by simp only [x]; linarith⟩, rfl⟩⟩
  obtain ⟨σ, L, hL, hxL, hLsub⟩ := D.cell_AY hx
  obtain ⟨δ, hδ, hδ'⟩ := next_interior D.hsW r.2
  have := arc_between (U := interior D.W) (σ := σ) (L := L) (by linarith [D.hb])
    (show D.eW r < x by simp only [x]; linarith)
    (show x < snext N D.l D.sW r by simp only [x, gW] at *; linarith)
    (show 0 < D.eW r - D.sW r by linarith [D.hsW.lt_se r r.2]) hδ
    (fun z h1 h2 => by rw [D.intW]; exact comp_interior r.2 (by linarith) h2)
    (fun z h1 h2 => by rw [D.intW]; exact hδ' z h1 h2)
    (fun v hv h => by have := hLsub hv; rw [D.R1] at this; exact this h) hxL
  simp only [gW] at hg ⊢
  linarith

end N3D

lemma len_le_of_sub {x z ℓ g' : ℝ} (hℓ : 0 ≤ ℓ) (hg : g' < N) (h : arc N x ℓ ⊆ arc N z g') :
    ℓ ≤ g' := by
  obtain ⟨y, hy, -⟩ := start_mem_of_subset hN.out hℓ hg h
  linarith [hy.1, hy.2]

namespace N3D

variable (D : N3D N)

/-- **Prop. n3, `j = 1`**: the traces lie in two short arcs, contrary to the pair bound -/
lemma j_ne_one : D.j ≠ 1 := by
  classical
  intro hj
  have hN4 := D.hN
  have hn := D.n3
  have hl := D.l3
  have ha0 : 0 ≤ D.a := by linarith [D.hb, D.hba]
  obtain ⟨q0, hq0⟩ := Finset.card_eq_one.1 hj
  have hgp : ∀ r, D.gp r = q0 := fun r => by
    have : D.gp r ∈ D.Jset := Finset.mem_filter.2 ⟨mem_univ _, ⟨r, D.mem_Fq.2 rfl⟩⟩
    rw [Jset] at this
    rw [show univ.filter (fun q => (D.Fq q).Nonempty) = {q0} from hq0] at this
    exact Finset.mem_singleton.1 this
  have hF : D.Fq q0 = Finset.univ := Finset.eq_univ_of_forall fun r => D.mem_Fq.2 (hgp r)
  have hne : (D.Fq q0).Nonempty := by rw [hF]; exact ⟨⟨0, by omega⟩, mem_univ _⟩
  have hch := (D.gap_chain q0 hne).2 (by rw [hF, Finset.card_univ, Fintype.card_fin]; omega)
  rw [hF, Finset.card_univ, Fintype.card_fin, D.lenW] at hch
  obtain ⟨G, hGdef⟩ : ∃ G, G = D.g q0 := ⟨_, rfl⟩
  obtain ⟨E0, hE0⟩ : ∃ E0, E0 = D.eY q0 := ⟨_, rfl⟩
  rw [← hGdef] at hch
  have hsumg : ∑ q, (D.g q - D.b) = 3 - D.n * D.b := by
    rw [Finset.sum_sub_distrib, D.sum_g, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hG : G ≤ 3 - (D.n - 1) * D.b := by
    have := Finset.single_le_sum (f := fun q => D.g q - D.b) (fun q _ => by linarith [D.b_lt_g q])
      (mem_univ q0)
    rw [hsumg] at this; rw [hGdef]; linarith
  have hG3 : G ≤ 3 := by rw [hGdef]; exact D.g_le q0
  have h6 : (6 : ℝ) ≤ D.n + D.l := by exact_mod_cast (by omega : 6 ≤ D.n + D.l)
  have hshort : ∀ q, q ≠ q0 → D.g q < D.a := by
    intro q hq
    by_contra hge; push_neg at hge
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q => D.g q - D.b) (Finset.subset_univ {q0, q})
      (fun q _ _ => by linarith [D.b_lt_g q])
    rw [Finset.sum_pair (Ne.symm hq), hsumg] at this
    have : (1 : ℝ) * D.b ≤ ((D.n : ℝ) + D.l - 5) * D.b := by nlinarith [D.hb]
    linarith [D.hab, D.hb]
  -- the trace of `W` lies in a short arc
  have hKW : D.KW ⊆ arc N (E0 + D.a) (G - D.a) := by
    intro z hz
    obtain ⟨ζ, rfl⟩ := QuotientAddGroup.mk_surjective z
    have hsub : arc N (ζ - D.a) D.a ⊆ ⋃ q : Fin D.n, arc N (D.eY q) (D.g q) := by
      rw [← D.compl_intY]
      rintro _ ⟨v, hv, rfl⟩
      apply D.KWA
      refine ⟨_, hz, ((ζ - v : ℝ) : AddCircle N), D.hA ▸ Or.inl ⟨ζ - v, ⟨by linarith [hv.2],
        by linarith [hv.1]⟩, rfl⟩, ?_⟩
      show ((ζ : ℝ) : AddCircle N) - ((ζ - v : ℝ) : AddCircle N) = ((v : ℝ) : AddCircle N)
      rw [AddCircle.coe_sub]; abel
    obtain ⟨q, hq⟩ := subset_one_of_preconnected (isPreconnected_arc _ _)
      ⟨_, mem_arc_self _ _ ha0⟩ _ (fun q => isClosed_arc _ _) D.gaps_dis hsub
    have hgN : D.g q < N := by linarith [D.g_le q]
    have hqq : q = q0 := by
      by_contra hne'
      have := len_le_of_sub ha0 hgN hq
      linarith [hshort q hne']
    rw [hqq] at hq hgN
    obtain ⟨y, hy, he⟩ := start_mem_of_subset hN.out ha0 hgN hq
    rw [← hGdef, ← hE0] at hy
    refine ⟨y + D.a, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    simp only [AddCircle.coe_add, AddCircle.coe_sub] at he ⊢
    rw [he]; abel
  -- the big arc outside the gap `q0`
  have hE0Y : ((E0 : ℝ) : AddCircle N) ∈ D.Y := by
    rw [D.hY, hE0]
    exact mem_iUnion.2 ⟨q0, ⟨D.eY q0, ⟨by linarith [D.hsY.lt_se q0 q0.2], by linarith⟩, rfl⟩⟩
  have hbig : arc N (E0 + G) (4 - G + D.a) ⊆ (interior D.W)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hx4 : x ≤ E0 + 4
    · intro hint
      rw [D.intW] at hint
      obtain ⟨r, hr⟩ := mem_iUnion.1 hint
      rw [oarc_sub] at hr
      obtain ⟨w, hw, hwe⟩ := hr
      have hs := D.ofs_spec r
      rw [hgp r, ← hGdef, ← hE0] at hs
      have hc : ((x : ℝ) : AddCircle N) = ((E0 + D.ofs r + (w - D.sW r) : ℝ) : AddCircle N) := by
        rw [← hwe]
        have hw' : (w : ℝ) = D.sW r + (w - D.sW r) := by ring
        conv_lhs => rw [hw']
        simp only [AddCircle.coe_add] at hs ⊢
        rw [hs.2.2]
      have := eq_of_coe_eq hN.out hc (by
        rw [abs_lt]; constructor <;> linarith [hw.1, hw.2, hx.1, hs.1, hs.2.1])
      linarith [hw.2, hx.1, hs.2.1]
    · push_neg at hx4
      have hmem : ((x : ℝ) : AddCircle N) ∈ D.A + D.Y := by
        refine ⟨((x - E0 - 4 : ℝ) : AddCircle N), D.hA ▸ Or.inl ⟨x - E0 - 4, ⟨by linarith,
          by linarith [hx.2]⟩, rfl⟩, _, hE0Y, ?_⟩
        show ((x - E0 - 4 : ℝ) : AddCircle N) + ((E0 : ℝ) : AddCircle N) = ((x : ℝ) : AddCircle N)
        rw [← AddCircle.coe_add]
        have : x - E0 - 4 + E0 = x - N := by rw [hN4]; ring
        rw [this, AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
      rw [D.R1] at hmem; exact hmem
  have hgWN : ∀ r, D.gW r < N := fun r => by linarith [D.gW_le r]
  obtain ⟨r0, hr0⟩ := subset_one_of_preconnected (isPreconnected_arc _ _)
    ⟨_, mem_arc_self _ _ (by linarith)⟩ _ (fun r => isClosed_arc _ _) D.gapsW_dis
    (D.compl_intW ▸ hbig)
  have hbigl := len_le_of_sub (by linarith) (hgWN r0) hr0
  have hsumgW : ∑ r, (D.gW r - D.b) = 3 - D.l * D.b := by
    rw [Finset.sum_sub_distrib, D.sum_gW, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hgW0 : D.gW r0 ≤ 3 - (D.l - 1) * D.b := by
    have := Finset.single_le_sum (f := fun r => D.gW r - D.b) (fun r _ => by linarith [D.b_lt_gW r])
      (mem_univ r0)
    rw [hsumgW] at this; linarith
  -- the trace of `Y` lies in a short arc
  have hKY : D.KY ⊆ arc N (D.eW r0) (D.gW r0 - D.a) := by
    intro y hy
    obtain ⟨η, rfl⟩ := QuotientAddGroup.mk_surjective y
    have hsub : arc N η D.a ⊆ ⋃ r : Fin D.l, arc N (D.eW r) (D.gW r) := by
      rw [← D.compl_intW]
      rintro _ ⟨v, hv, rfl⟩
      apply D.KYA
      refine ⟨_, hy, ((v - η : ℝ) : AddCircle N), D.hA ▸ Or.inl ⟨v - η, ⟨by linarith [hv.1],
        by linarith [hv.2]⟩, rfl⟩, ?_⟩
      show ((η : ℝ) : AddCircle N) + ((v - η : ℝ) : AddCircle N) = ((v : ℝ) : AddCircle N)
      rw [← AddCircle.coe_add]; congr 1; ring
    obtain ⟨r, hr⟩ := subset_one_of_preconnected (isPreconnected_arc _ _)
      ⟨_, mem_arc_self _ _ ha0⟩ _ (fun r => isClosed_arc _ _) D.gapsW_dis hsub
    have hrr : r = r0 := by
      by_contra hne'
      have hlen := len_le_of_sub ha0 (hgWN r) hr
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r => D.gW r - D.b)
        (Finset.subset_univ {r0, r}) (fun r _ _ => by linarith [D.b_lt_gW r])
      rw [Finset.sum_pair (Ne.symm hne'), hsumgW] at this
      have : (1 : ℝ) * D.b ≤ ((D.n : ℝ) + D.l - 5) * D.b := by nlinarith [D.hb]
      linarith [D.hab, D.hb]
    rw [hrr] at hr
    exact start_mem_of_subset hN.out ha0 (hgWN r0) hr
  have : (4 : ℝ) * D.b ≤ ((D.n : ℝ) + D.l - 2) * D.b := by nlinarith [D.hb]
  exact D.pair (D.eW r0) (E0 + D.a) (D.gW r0 - D.a) (G - D.a) (by linarith [D.hab, D.hb])
    ⟨hKY, hKW⟩

end N3D

end BridgePlan.Contact
