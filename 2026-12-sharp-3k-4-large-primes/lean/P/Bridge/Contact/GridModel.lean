import P.Bridge.Contact.Translates
import P.Bridge.Contact.GridBuild
import P.Bridge.Contact.QuarterN3c

/-!
# §8 part B2b: closeness data from the circle model at one large index

The grid map `ψ = scaleTo ∘ ZMod.toAddCircle`, integer lifts of its values, the thickened normal
form `Ethick`, the margin lemma (full interiors), the transport of the trio properties under the
normalizing affine maps, Hausdorff closeness from `traceIn`, `traceDense`, `realize`, and the
assembly of `CloseData` at one index, which gives `not_three_translates` with the named hypothesis
that the trios of `F` are saturated (finding 3).
-/

open Set Finset MeasureTheory Filter Topology LowDensity
open scoped Pointwise

namespace BridgePlan.Contact

open CirclePlan

set_option linter.unusedSectionVars false

variable {N : ℝ} [hN : Fact (0 < N)]

/-- the grid map `a ↦ N a / p` on `ℝ / Nℤ` -/
noncomputable def psi (N : ℝ) [Fact (0 < N)] (p : ℕ) [NeZero p] : ZMod p →+ AddCircle N :=
  (scaleTo N (Fact.out : 0 < N).ne').toAddMonoidHom.comp ZMod.toAddCircle

lemma psi_int {p : ℕ} [NeZero p] (t : ℤ) :
    psi N p (t : ZMod p) = (((t : ℝ) * N / p : ℝ) : AddCircle N) := by
  simp only [psi, AddMonoidHom.coe_comp, Function.comp_apply, ZMod.toAddCircle_intCast]
  show AddCircle.equivAddCircle 1 N one_ne_zero _ (((t : ℝ) / p : ℝ) : AddCircle (1 : ℝ)) = _
  rw [AddCircle.equivAddCircle_apply_mk]
  congr 1; ring

lemma psi_lift {p : ℕ} [NeZero p] (a : ZMod p) (y : ℝ) (h : psi N p a = ((y : ℝ) : AddCircle N)) :
    ∃ z : ℤ, (z : ZMod p) = a ∧ (z : ℝ) * N / p = y := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have ha : ((a.val : ℤ) : ZMod p) = a := by simp
  rw [← ha, psi_int] at h
  obtain ⟨j, hj⟩ := (QuotientAddGroup.eq).1 h
  have hj' : (j : ℝ) * N = -((((a.val : ℤ) : ℝ)) * N / p) + y := by
    simpa [zsmul_eq_mul] using hj
  refine ⟨a.val + j * p, by push_cast; simp, ?_⟩
  push_cast
  field_simp
  push_cast at hj'
  field_simp at hj'
  linarith [hj']

/-- the normal form thickened by `δ` -/
def Ethick (N ε : ℝ) (w : Fin 3 → ℝ) (δ : ℝ) : Set (AddCircle N) :=
  arc N (-δ) (w 0 + 2 * δ) ∪ arc N (ε - δ) (w 1 + 2 * δ) ∪ arc N (2 * ε - δ) (w 2 + 2 * δ)

lemma norm_coe_le (x : ℝ) : ‖((x : ℝ) : AddCircle N)‖ ≤ |x| := by
  have := QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples N) (m := x)
  simpa using this

lemma thick_near_arc {c ℓ δ : ℝ} (hℓ : 0 ≤ ℓ) (hδ : 0 ≤ δ) {y : AddCircle N}
    (hy : y ∈ arc N (c - δ) (ℓ + 2 * δ)) : ∃ y' ∈ arc N c ℓ, ‖y - y'‖ ≤ δ := by
  obtain ⟨s, hs, rfl⟩ := hy
  refine ⟨((max c (min s (c + ℓ)) : ℝ) : AddCircle N), ⟨_, ⟨le_max_left _ _, max_le (by linarith)
    (min_le_right _ _)⟩, rfl⟩, ?_⟩
  rw [← AddCircle.coe_sub]
  refine (norm_coe_le _).trans ?_
  rw [abs_le]
  have h1 := hs.1
  have h2 := hs.2
  constructor
  · rcases le_total c (min s (c + ℓ)) with h | h
    · rw [max_eq_right h]; rcases le_total s (c + ℓ) with h' | h'
      · rw [min_eq_left h']; linarith
      · rw [min_eq_right h']; linarith
    · rw [max_eq_left h]; linarith
  · rcases le_total c (min s (c + ℓ)) with h | h
    · rw [max_eq_right h]; rcases le_total s (c + ℓ) with h' | h'
      · rw [min_eq_left h']; linarith
      · rw [min_eq_right h']; linarith
    · rw [max_eq_left h]
      have : min s (c + ℓ) ≤ c := h
      rcases le_total s (c + ℓ) with h' | h'
      · rw [min_eq_left h'] at this; linarith
      · rw [min_eq_right h'] at this; linarith

lemma thick_near {ε : ℝ} {w : Fin 3 → ℝ} (hw : ∀ k, 0 < w k) {δ : ℝ} (hδ : 0 ≤ δ)
    {y : AddCircle N} (hy : y ∈ Ethick N ε w δ) : ∃ y' ∈ Enorm N ε w, ‖y - y'‖ ≤ δ := by
  rcases hy with (h | h) | h
  · obtain ⟨y', h', hn⟩ := thick_near_arc (c := 0) (hw 0).le hδ (by simpa using h)
    exact ⟨y', Enorm_arc0 ε w h', hn⟩
  · obtain ⟨y', h', hn⟩ := thick_near_arc (hw 1).le hδ h
    exact ⟨y', Enorm_arc1 ε w h', hn⟩
  · obtain ⟨y', h', hn⟩ := thick_near_arc (hw 2).le hδ h
    exact ⟨y', Enorm_arc2 ε w h', hn⟩

lemma E_closure {ε : ℝ} {w : Fin 3 → ℝ} (hw : ∀ k, 0 < w k) :
    Enorm N ε w ⊆ closure (interior (Enorm N ε w)) := by
  have h : ∀ {c ℓ : ℝ}, 0 < ℓ → arc N c ℓ ⊆ Enorm N ε w →
      arc N c ℓ ⊆ closure (interior (Enorm N ε w)) := fun hℓ hE => by
    rw [← closure_oarc hℓ]; exact closure_mono (oarc_sub_int hE)
  rintro x ((hx | hx) | hx)
  · exact h (hw 0) (Enorm_arc0 ε w) hx
  · exact h (hw 1) (Enorm_arc1 ε w) hx
  · exact h (hw 2) (Enorm_arc2 ε w) hx

/-- `0 ∉ int E + E + E` -/
lemma no_zero_KEE {S : Set (AddCircle N)} (hav : (0 : AddCircle N) ∉ interior S + interior S + interior S)
    (hcl : S ⊆ closure (interior S)) {x y z : AddCircle N} (hx : x ∈ interior S) (hy : y ∈ S)
    (hz : z ∈ S) : x + y + z ≠ 0 := by
  intro h0
  have hxy : x = -y - z := by rw [← sub_eq_zero, show x - (-y - z) = x + y + z by abel, h0]
  have hf : Continuous fun y' : AddCircle N => -y' - z := continuous_neg.sub continuous_const
  obtain ⟨y', ⟨hy'V, hy'I⟩⟩ := mem_closure_iff.1 (hcl hy) _ (isOpen_interior.preimage hf)
    (show -y - z ∈ interior S by rw [← hxy]; exact hx)
  have hg : Continuous fun z' : AddCircle N => -y' - z' := continuous_const.sub continuous_id
  obtain ⟨z', ⟨hz'W, hz'I⟩⟩ := mem_closure_iff.1 (hcl hz) _ (isOpen_interior.preimage hg) hy'V
  exact hav ⟨_, ⟨_, hz'W, _, hy'I, rfl⟩, _, hz'I, by show -y' - z' + y' + z' = 0; abel⟩

/-- **the margin** (full interiors): a point of the middle half of a component of `E` and two points
of the `δ`-thickening of `E` never sum to `0`, for small `δ` -/
theorem margin {ε : ℝ} {w : Fin 3 → ℝ} (hε : ε = 1 ∨ ε = -1) (hw : ∀ k, 0 < w k)
    (hav : (0 : AddCircle N) ∉ interior (Enorm N ε w) + interior (Enorm N ε w) +
      interior (Enorm N ε w)) :
    ∃ δ0 > 0, ∀ δ, 0 ≤ δ → δ ≤ δ0 → ∀ k : Fin 3, ∀ x : ℝ, (k : ℕ) * ε + w k / 4 ≤ x →
      x ≤ (k : ℕ) * ε + 3 * w k / 4 → ∀ y ∈ Ethick N ε w δ, ∀ z ∈ Ethick N ε w δ,
        ((x : ℝ) : AddCircle N) + y + z ≠ 0 := by
  set E := Enorm N ε w
  set K : Set (AddCircle N) := ⋃ k : Fin 3,
    ((↑) : ℝ → AddCircle N) '' Icc ((k : ℕ) * ε + w k / 4) ((k : ℕ) * ε + 3 * w k / 4)
  have hKc : IsCompact K := isCompact_iUnion fun k =>
    (isCompact_Icc).image (AddCircle.continuous_mk' N)
  have hEc : IsCompact E := ((isCompact_arc _ _).union (isCompact_arc _ _)).union (isCompact_arc _ _)
  have hKint : K ⊆ interior E := by
    intro v hv
    obtain ⟨k, hk⟩ := mem_iUnion.1 hv
    obtain ⟨x, hx, rfl⟩ := hk
    have hwk := hw k
    have hmem : ((x : ℝ) : AddCircle N) ∈ oarc N ((k : ℕ) * ε) (w k) :=
      mem_oarc_of (by linarith [hx.1]) (by linarith [hx.2])
    fin_cases k
    · exact oarc_sub_int (Enorm_arc0 ε w) (by simpa using hmem)
    · exact oarc_sub_int (Enorm_arc1 ε w) (by simpa using hmem)
    · exact oarc_sub_int (Enorm_arc2 ε w) (by simpa using hmem)
  have hT : IsCompact (K + E + E) := (hKc.add hEc).add hEc
  have h0T : (0 : AddCircle N) ∉ K + E + E := by
    rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, h⟩
    exact no_zero_KEE hav (E_closure hw) (hKint hx) hy hz h
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 (hT.isClosed.isOpen_compl.mem_nhds h0T)
  refine ⟨η / 3, by positivity, fun δ hδ0 hδ k x hx1 hx2 y hy z hz h => ?_⟩
  obtain ⟨y', hy'E, hyy⟩ := thick_near hw hδ0 hy
  obtain ⟨z', hz'E, hzz⟩ := thick_near hw hδ0 hz
  have hxK : ((x : ℝ) : AddCircle N) ∈ K := mem_iUnion.2 ⟨k, x, ⟨hx1, hx2⟩, rfl⟩
  have hmem : ((x : ℝ) : AddCircle N) + y' + z' ∈ K + E + E := ⟨_, ⟨_, hxK, _, hy'E, rfl⟩, _, hz'E, rfl⟩
  apply hball _ hmem
  rw [Metric.mem_ball, dist_zero_right]
  have : ((x : ℝ) : AddCircle N) + y' + z' = -((y - y') + (z - z')) := by
    rw [← sub_eq_zero, show ((x : ℝ) : AddCircle N) + y' + z' - -((y - y') + (z - z')) =
      ((x : ℝ) : AddCircle N) + y + z by abel, h]
  rw [this, norm_neg]
  calc ‖(y - y') + (z - z')‖ ≤ ‖y - y'‖ + ‖z - z'‖ := norm_add_le _ _
    _ ≤ δ + δ := add_le_add hyy hzz
    _ < η := by linarith

/-! ### Transport of the trio properties under `a ↦ λ a − t_q` with `Σ t_q = 0` -/

/-- saturation of a trio (lowdensity `Extremal.saturated`, finding 3) -/
def TrioSat {p : ℕ} [Fact p.Prime] (A B C : Finset (ZMod p)) : Prop :=
  (∀ x, x ∉ A → ∃ b ∈ B, ∃ c ∈ C, x + b + c = 0) ∧ (∀ x, x ∉ B → ∃ a ∈ A, ∃ c ∈ C, a + x + c = 0) ∧
    (∀ x, x ∉ C → ∃ a ∈ A, ∃ b ∈ B, a + b + x = 0)

section Affine

variable {p : ℕ} [Fact p.Prime] (lam : ZMod p) (hlam : lam ≠ 0) (t : Fin 3 → ZMod p)

/-- the normalized side -/
def aff (q : Fin 3) (X : Finset (ZMod p)) : Finset (ZMod p) := X.image (fun a => lam * a - t q)

include hlam in
lemma aff_inj (q : Fin 3) : Function.Injective (fun a : ZMod p => lam * a - t q) := fun a b h => by
  have : lam * a = lam * b := by simpa using h
  exact mul_left_cancel₀ hlam this

include hlam in
lemma card_aff (q : Fin 3) (X : Finset (ZMod p)) : (aff lam t q X).card = X.card :=
  Finset.card_image_of_injective _ (aff_inj lam hlam t q)

include hlam in
lemma mem_aff {q : Fin 3} {X : Finset (ZMod p)} {x : ZMod p} :
    x ∈ aff lam t q X ↔ lam⁻¹ * (x + t q) ∈ X := by
  simp only [aff, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rwa [show lam⁻¹ * (lam * a - t q + t q) = a by field_simp; ring]
  · intro h
    exact ⟨_, h, by field_simp; ring⟩

lemma translate_aff_of {i j : Fin 3} {X X' : Finset (ZMod p)} (h : IsTranslate X X') :
    IsTranslate (aff lam t i X) (aff lam t j X') := by
  obtain ⟨s, rfl⟩ := h
  refine ⟨lam * s - t i + t j, ?_⟩
  simp only [aff, Finset.image_image]
  congr 1; funext b; simp only [Function.comp]; ring

include hlam in
lemma aff_aff (q : Fin 3) (X : Finset (ZMod p)) :
    aff lam⁻¹ (fun q => -(lam⁻¹ * t q)) q (aff lam t q X) = X := by
  simp only [aff, Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := X)]
  congr 1; funext a; simp only [Function.comp, id]; field_simp; ring

include hlam in
lemma translate_aff {i j : Fin 3} {X X' : Finset (ZMod p)} :
    IsTranslate (aff lam t i X) (aff lam t j X') ↔ IsTranslate X X' := by
  refine ⟨fun h => ?_, translate_aff_of lam t⟩
  have := translate_aff_of lam⁻¹ (fun q => -(lam⁻¹ * t q)) (i := i) (j := j) h
  rwa [aff_aff lam hlam, aff_aff lam hlam] at this

variable (X : Fin 3 → Finset (ZMod p))

include hlam in
lemma trioR_aff : trioR (aff lam t 0 (X 0)) (aff lam t 1 (X 1)) (aff lam t 2 (X 2)) =
    trioR (X 0) (X 1) (X 2) := by
  unfold trioR; rw [card_aff lam hlam, card_aff lam hlam, card_aff lam hlam]

include hlam in
lemma delta_aff (r : ℤ) (i j l : Fin 3) :
    delta r (aff lam t i (X i)) (aff lam t j (X j)) (aff lam t l (X l)) = delta r (X i) (X j) (X l) := by
  unfold delta
  have e1 := translate_aff lam hlam t (i := i) (j := j) (X := X i) (X' := X j)
  have e2 := translate_aff lam hlam t (i := i) (j := l) (X := X i) (X' := X l)
  have e3 := translate_aff lam hlam t (i := j) (j := l) (X := X j) (X' := X l)
  rw [card_aff lam hlam, card_aff lam hlam]
  by_cases c : (0 ≤ r ∧ (IsTranslate (X i) (X j) ∨ IsTranslate (X i) (X l))) ∨
      (2 ≤ r ∧ IsTranslate (X j) (X l) ∧ ((X j).card : ℤ) = r + 4 ∧ ((X l).card : ℤ) = r + 4)
  · rw [if_pos c, if_pos (by rwa [e1, e2, e3])]
  · rw [if_neg c, if_neg (by rwa [e1, e2, e3])]

include hlam in
lemma admissible_aff (ht : t 0 + t 1 + t 2 = 0) (h : Admissible (X 0) (X 1) (X 2)) :
    Admissible (aff lam t 0 (X 0)) (aff lam t 1 (X 1)) (aff lam t 2 (X 2)) := by
  obtain ⟨n0, n1, n2, hav, h0, h1, h2⟩ := h
  refine ⟨n0.image _, n1.image _, n2.image _, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb c hc
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hc
    intro hs
    apply hav a' ha' b' hb' c' hc'
    have : lam * (a' + b' + c') = 0 := by linear_combination hs + ht
    exact (mul_eq_zero.1 this).resolve_left hlam
  · rw [trioR_aff lam hlam, card_aff lam hlam]
    have := delta_aff lam hlam t X (trioR (X 0) (X 1) (X 2)) 0 1 2
    rw [this]; exact h0
  · rw [trioR_aff lam hlam, card_aff lam hlam]
    have := delta_aff lam hlam t X (trioR (X 0) (X 1) (X 2)) 1 0 2
    rw [this]; exact h1
  · rw [trioR_aff lam hlam, card_aff lam hlam]
    have := delta_aff lam hlam t X (trioR (X 0) (X 1) (X 2)) 2 0 1
    rw [this]; exact h2

include hlam in
lemma sat_aff (ht : t 0 + t 1 + t 2 = 0) (h : TrioSat (X 0) (X 1) (X 2)) :
    TrioSat (aff lam t 0 (X 0)) (aff lam t 1 (X 1)) (aff lam t 2 (X 2)) := by
  obtain ⟨s0, s1, s2⟩ := h
  have hx : ∀ (q : Fin 3) (x : ZMod p), x = lam * (lam⁻¹ * (x + t q)) - t q := fun q x => by
    field_simp; ring
  refine ⟨fun x hx0 => ?_, fun x hx1 => ?_, fun x hx2 => ?_⟩
  · obtain ⟨b, hb, c, hc, he⟩ := s0 _ (fun h' => hx0 ((mem_aff lam hlam t).2 h'))
    refine ⟨lam * b - t 1, Finset.mem_image.2 ⟨b, hb, rfl⟩, lam * c - t 2,
      Finset.mem_image.2 ⟨c, hc, rfl⟩, ?_⟩
    rw [hx 0 x]; linear_combination lam * he - ht
  · obtain ⟨a, ha, c, hc, he⟩ := s1 _ (fun h' => hx1 ((mem_aff lam hlam t).2 h'))
    refine ⟨lam * a - t 0, Finset.mem_image.2 ⟨a, ha, rfl⟩, lam * c - t 2,
      Finset.mem_image.2 ⟨c, hc, rfl⟩, ?_⟩
    rw [hx 1 x]; linear_combination lam * he - ht
  · obtain ⟨a, ha, b, hb, he⟩ := s2 _ (fun h' => hx2 ((mem_aff lam hlam t).2 h'))
    refine ⟨lam * a - t 0, Finset.mem_image.2 ⟨a, ha, rfl⟩, lam * b - t 1,
      Finset.mem_image.2 ⟨b, hb, rfl⟩, ?_⟩
    rw [hx 2 x]; linear_combination lam * he - ht

end Affine

/-! ### Hausdorff closeness of the grid images to the traces -/

section Haus

variable {F : FailSeq}

/-- the circle image of a grid point at index `n` -/
noncomputable def gimg (M : CircleModel F) (n : ℕ) (x : ZMod (F.p n)) : AddCircle M.N :=
  letI := F.fact n
  scaleTo M.N M.Npos.ne' (ZMod.toAddCircle (M.kfreq n * x))

lemma cont_sχ (M : CircleModel F) : Continuous fun a : Amb => scaleTo M.N M.Npos.ne' (M.χ a) :=
  (AddCircle.continuous_equivAddCircle 1 M.N one_ne_zero M.Npos.ne').comp M.χ.continuous

lemma haus_in (M : CircleModel F) (q : Fin 3) {V : Set (AddCircle M.N)} (hV : IsOpen V)
    (hKV : M.K q ⊆ V) : ∀ᶠ n in Uf, ∀ x ∈ F.X q n, gimg M n x ∈ V := by
  set U := (fun a : Amb => scaleTo M.N M.Npos.ne' (M.χ a)) ⁻¹' V
  have hU : IsOpen U := hV.preimage (cont_sχ M)
  have hKU : M.Cr.K q ⊆ U := fun a ha => hKV (by rw [M.hK q]; exact ⟨M.χ a, ⟨a, ha, rfl⟩, rfl⟩)
  filter_upwards [M.Cr.traceIn q U hU hKU, M.realize] with n h1 h2 x hx
  have := h1 ⟨x, hx, rfl⟩
  simp only [U, Set.mem_preimage] at this
  rw [h2 x] at this
  exact this

lemma haus_meet (M : CircleModel F) (q : Fin 3) {V : Set (AddCircle M.N)} (hV : IsOpen V)
    (hKV : (V ∩ M.K q).Nonempty) : ∀ᶠ n in Uf, ∃ x ∈ F.X q n, gimg M n x ∈ V := by
  set U := (fun a : Amb => scaleTo M.N M.Npos.ne' (M.χ a)) ⁻¹' V
  have hU : IsOpen U := hV.preimage (cont_sχ M)
  have hKU : (U ∩ M.Cr.K q).Nonempty := by
    obtain ⟨v, hvV, hvK⟩ := hKV
    rw [M.hK q] at hvK
    obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hvK
    exact ⟨a, hvV, ha⟩
  filter_upwards [M.Cr.traceDense q U hU hKU, M.realize] with n h1 h2
  obtain ⟨_, hU', ⟨x, hx, rfl⟩⟩ := h1
  refine ⟨x, hx, ?_⟩
  simp only [U, Set.mem_preimage] at hU'
  rw [h2 x] at hU'
  exact hU'

lemma eventually_p_ge (P : ℕ) : ∀ᶠ n in Uf, P ≤ F.p n := by
  have h : ∀ᶠ n in (Filter.cofinite : Filter ℕ), P ≤ n := by
    rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop P
  filter_upwards [hyperfilter_le_cofinite h] with n hn
  exact hn.trans (F.mono.id_le n)

end Haus

/-! ### Closeness data at one index -/

/-- the open thickening of the normal form -/
noncomputable def Eopen (N ε : ℝ) (w : Fin 3 → ℝ) (δ : ℝ) : Set (AddCircle N) :=
  ⋃ k : Fin 3, oarc N ((k : ℕ) * ε - δ / 2) (w k + δ)

lemma isOpen_Eopen (ε : ℝ) (w : Fin 3 → ℝ) (δ : ℝ) : IsOpen (Eopen N ε w δ) :=
  isOpen_iUnion fun k => isOpen_oarc _ _

lemma E_sub_Eopen {ε : ℝ} {w : Fin 3 → ℝ} {δ : ℝ} (hδ : 0 < δ) : Enorm N ε w ⊆ Eopen N ε w δ := by
  have h : ∀ k : Fin 3, ∀ {c : ℝ}, c = (k : ℕ) * ε → arc N c (w k) ⊆ Eopen N ε w δ := by
    rintro k c rfl _ ⟨x, hx, rfl⟩
    exact mem_iUnion.2 ⟨k, mem_oarc_of (by linarith [hx.1]) (by linarith [hx.2])⟩
  rintro x ((hx | hx) | hx)
  · exact h 0 (by simp) hx
  · exact h 1 (by simp) hx
  · exact h 2 (by rw [show ((2 : Fin 3) : ℕ) = 2 from rfl]; push_cast; ring) hx

/-- the sign map -/
def sgn (refl : Bool) {G : Type*} [AddCommGroup G] (a : G) : G := if refl then -a else a

lemma sgn_add (refl : Bool) {G : Type*} [AddCommGroup G] (a b : G) :
    sgn refl (a + b) = sgn refl a + sgn refl b := by
  cases refl <;> simp [sgn] <;> abel

lemma sgn_sgn (refl : Bool) {G : Type*} [AddCommGroup G] (a : G) : sgn refl (sgn refl a) = a := by
  cases refl <;> simp [sgn]

lemma mem_sgn_vadd {refl : Bool} {u v : AddCircle N} {S : Set (AddCircle N)}
    (h : v ∈ u +ᵥ (if refl then -S else S)) : sgn refl v - sgn refl u ∈ S := by
  obtain ⟨s, hs, rfl⟩ := h
  cases refl
  · simpa [sgn] using hs
  · simp only [↓reduceIte] at hs
    simpa [sgn] using hs

/-- **closeness data at one index**, from the closeness of the grid images to the cores -/
theorem close_at (hN4 : N = 4) {p : ℕ} [Fact p.Prime] (X : Fin 3 → Finset (ZMod p))
    (adm : Admissible (X 0) (X 1) (X 2)) (sat : TrioSat (X 0) (X 1) (X 2))
    (r2 : 2 ≤ trioR (X 0) (X 1) (X 2)) (kf : ZMod p) (hkf : kf ≠ 0)
    (εZ : ℤ) (hε : εZ = 1 ∨ εZ = -1) (w : Fin 3 → ℝ) (hw : ∀ k, 0 < w k) (hwsum : w 0 + w 1 + w 2 = 1)
    (hwneg : εZ = -1 → 2 * w 0 + w 1 = 1 ∧ w 1 + 2 * w 2 = 1)
    (refl : Bool) (u : Fin 3 → AddCircle N) (hu : u 0 + u 1 + u 2 = 0)
    (δ : ℝ) (hδ : 0 < δ) (hδw : ∀ k, 16 * δ ≤ w k) (hδs : ∀ k, 4 * δ < 1 - w k)
    (hmar : ∀ k : Fin 3, ∀ x : ℝ, (k : ℕ) * (εZ : ℝ) + w k / 4 ≤ x →
      x ≤ (k : ℕ) * (εZ : ℝ) + 3 * w k / 4 → ∀ y ∈ Ethick N εZ w δ, ∀ z ∈ Ethick N εZ w δ,
        ((x : ℝ) : AddCircle N) + y + z ≠ 0)
    (hp1 : 16 ≤ δ * p) (hp2 : ∀ k, 64 ≤ w k * p)
    (hnear : ∀ q, ∀ x ∈ X q, psi N p (kf * x) ∈ u q +ᵥ
      (if refl then -Eopen N εZ w δ else Eopen N εZ w δ))
    (hd0 : ∀ q (k : Fin 3), ∃ x ∈ X q, psi N p (kf * x) ∈ u q +ᵥ
      (if refl then -oarc N ((k : ℕ) * εZ - δ / 4) (δ / 2) else oarc N ((k : ℕ) * εZ - δ / 4) (δ / 2)))
    (hd1 : ∀ q (k : Fin 3), ∃ x ∈ X q, psi N p (kf * x) ∈ u q +ᵥ
      (if refl then -oarc N ((k : ℕ) * εZ + w k - δ / 4) (δ / 2)
        else oarc N ((k : ℕ) * εZ + w k - δ / 4) (δ / 2))) : False := by
  classical
  have hpp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  -- the normalization
  set σZ : ZMod p := if refl then -1 else 1
  have hσ : σZ ≠ 0 := by simp only [σZ]; split_ifs <;> simp
  set lam := σZ * kf
  have hlam : lam ≠ 0 := mul_ne_zero hσ hkf
  have hpsiσ : ∀ a : ZMod p, psi N p (σZ * a) = sgn refl (psi N p a) := fun a => by
    simp only [σZ, sgn]; split_ifs <;> simp
  obtain ⟨v0, hv0⟩ := QuotientAddGroup.mk_surjective (sgn refl (u 0))
  obtain ⟨v1, hv1⟩ := QuotientAddGroup.mk_surjective (sgn refl (u 1))
  set v : Fin 3 → ℝ := ![v0, v1, -v0 - v1]
  have hv : ∀ q, ((v q : ℝ) : AddCircle N) = sgn refl (u q) := by
    intro q
    fin_cases q
    · exact hv0
    · exact hv1
    · show ((-v0 - v1 : ℝ) : AddCircle N) = sgn refl (u 2)
      have h2 : u 2 = -(u 0 + u 1) := by rw [← sub_eq_zero, ← hu]; abel
      have hv0' : ((v0 : ℝ) : AddCircle N) = sgn refl (u 0) := hv0
      have hv1' : ((v1 : ℝ) : AddCircle N) = sgn refl (u 1) := hv1
      rw [h2, AddCircle.coe_sub, AddCircle.coe_neg, hv0', hv1']
      cases refl <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte] <;> abel
  set T : Fin 3 → ℤ := ![round (v0 * p / N), round (v1 * p / N),
    -round (v0 * p / N) - round (v1 * p / N)]
  set t : Fin 3 → ZMod p := fun q => (T q : ZMod p)
  have ht : t 0 + t 1 + t 2 = 0 := by
    simp only [t, T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    push_cast; ring
  have hs : ∀ q, |(T q : ℝ) * N / p - v q| ≤ δ / 4 := by
    have r0 := abs_sub_round (v0 * p / N)
    have r1 := abs_sub_round (v1 * p / N)
    have hN : (0 : ℝ) < N := hN.out
    have key : ∀ (a : ℝ) (m : ℤ), |a * p / N - m| ≤ 1 →
        |(m : ℝ) * N / p - a| ≤ δ / 4 := fun a m h => by
      rw [hN4] at h ⊢
      have e : (m : ℝ) * 4 / p - a = -(4 / p) * (a * p / 4 - m) := by field_simp; ring
      rw [e, abs_mul, abs_neg, abs_of_pos (by positivity)]
      calc 4 / p * |a * p / 4 - m| ≤ 4 / p * 1 := by gcongr
        _ ≤ δ / 4 := by rw [mul_one, div_le_iff₀ hpp]; linarith
    intro q
    fin_cases q
    · exact key v0 (round (v0 * p / N)) (by linarith)
    · exact key v1 (round (v1 * p / N)) (by linarith)
    · refine key _ _ ?_
      simp only [T, v, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      push_cast
      have : (-v0 - v1) * p / N - (-(round (v0 * p / N) : ℝ) - round (v1 * p / N)) =
          -((v0 * p / N - round (v0 * p / N)) + (v1 * p / N - round (v1 * p / N))) := by ring
      rw [this, abs_neg]
      calc _ ≤ |v0 * p / N - round (v0 * p / N)| + |v1 * p / N - round (v1 * p / N)| := abs_add_le _ _
        _ ≤ 1 := by linarith
  set Y : Fin 3 → Finset (ZMod p) := fun q => aff lam t q (X q)
  -- the value of `ψ` on a normalized point
  have hpsiY : ∀ q x, psi N p (lam * x - t q) = (sgn refl (psi N p (kf * x)) - sgn refl (u q)) -
      (((T q : ℝ) * N / p - v q : ℝ) : AddCircle N) := by
    intro q x
    rw [map_sub, show lam * x = σZ * (kf * x) by ring, hpsiσ, psi_int, AddCircle.coe_sub, hv]; abel
  have hlift : ∀ (y : ZMod p) (r : ℝ), psi N p y = ((r : ℝ) : AddCircle N) →
      ∃ z : ℤ, (z : ZMod p) = y ∧ 4 * (z : ℝ) = r * p := by
    intro y r h
    obtain ⟨z, hz, hzr⟩ := psi_lift y r h
    refine ⟨z, hz, ?_⟩
    rw [hN4] at hzr
    field_simp at hzr
    linarith
  -- near
  have hnear' : ∀ q, ∀ a ∈ Y q, ∃ k : Fin 3, ∃ z : ℤ, (z : ZMod p) = a ∧
      ((k : ℕ) * (εZ : ℝ) - δ) * p ≤ 4 * (z : ℝ) ∧ 4 * (z : ℝ) ≤ ((k : ℕ) * (εZ : ℝ) + w k + δ) * p := by
    intro q a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    have hm := mem_sgn_vadd (hnear q x hx)
    obtain ⟨k, hk⟩ := mem_iUnion.1 hm
    obtain ⟨r, hr, hre⟩ := hk
    have hval : psi N p (lam * x - t q) =
        ((r - ((T q : ℝ) * N / p - v q) : ℝ) : AddCircle N) := by
      rw [hpsiY, ← hre, ← AddCircle.coe_sub]
    obtain ⟨z, hz, hz4⟩ := hlift _ _ hval
    have hsq := hs q
    rw [abs_le] at hsq
    refine ⟨k, z, hz, ?_, ?_⟩
    · rw [hz4]; exact mul_le_mul_of_nonneg_right (by linarith [hr.1]) hpp.le
    · rw [hz4]; exact mul_le_mul_of_nonneg_right (by linarith [hr.2]) hpp.le
  have hthick : ∀ q, ∀ a ∈ Y q, psi N p a ∈ Ethick N εZ w δ := by
    intro q a ha
    obtain ⟨k, z, hz, h1, h2⟩ := hnear' q a ha
    rw [← hz, psi_int]
    have e : (z : ℝ) * N / p = 4 * z / p := by rw [hN4]; ring
    rw [e]
    have b1 : (k : ℕ) * (εZ : ℝ) - δ ≤ 4 * z / p := by rw [le_div_iff₀ hpp]; linarith
    have b2 : 4 * z / p ≤ (k : ℕ) * (εZ : ℝ) + w k + δ := by rw [div_le_iff₀ hpp]; linarith
    fin_cases k
    · refine Or.inl (Or.inl ⟨_, ⟨?_, ?_⟩, rfl⟩) <;> simp at b1 b2 <;> linarith
    · refine Or.inl (Or.inr ⟨_, ⟨?_, ?_⟩, rfl⟩) <;> simp at b1 b2 <;> linarith
    · refine Or.inr ⟨_, ⟨?_, ?_⟩, rfl⟩ <;> norm_num at b1 b2 <;> linarith
  -- dense
  have hdense : ∀ q (c : ℝ), (∃ x ∈ X q, psi N p (kf * x) ∈ u q +ᵥ
      (if refl then -oarc N (c - δ / 4) (δ / 2) else oarc N (c - δ / 4) (δ / 2))) →
      ∃ z : ℤ, (z : ZMod p) ∈ Y q ∧ |4 * (z : ℝ) - c * p| ≤ δ * p := by
    rintro q c ⟨x, hx, hxV⟩
    obtain ⟨r, hr, hre⟩ := mem_sgn_vadd hxV
    have hval : psi N p (lam * x - t q) =
        ((r - ((T q : ℝ) * N / p - v q) : ℝ) : AddCircle N) := by
      rw [hpsiY, ← hre, ← AddCircle.coe_sub]
    obtain ⟨z, hz, hz4⟩ := hlift _ _ hval
    refine ⟨z, by rw [hz]; exact Finset.mem_image.2 ⟨x, hx, rfl⟩, ?_⟩
    have hsq := hs q
    rw [abs_le] at hsq
    rw [hz4, abs_le]
    have h1 := hr.1
    have h2 := hr.2
    constructor
    · have : (-δ) * p ≤ (r - ((T q : ℝ) * N / p - v q) - c) * p :=
        mul_le_mul_of_nonneg_right (by linarith) hpp.le
      linarith
    · have : (r - ((T q : ℝ) * N / p - v q) - c) * p ≤ δ * p :=
        mul_le_mul_of_nonneg_right (by linarith) hpp.le
      linarith
  -- full interiors
  have hsatY := sat_aff lam hlam t X ht sat
  have hfull : ∀ q (k : Fin 3) (z : ℤ), ((k : ℕ) * (εZ : ℝ) + w k / 4) * p ≤ 4 * (z : ℝ) →
      4 * (z : ℝ) ≤ ((k : ℕ) * (εZ : ℝ) + 3 * w k / 4) * p → (z : ZMod p) ∈ Y q := by
    intro q k z h1 h2
    by_contra hz
    have hx1 : (k : ℕ) * (εZ : ℝ) + w k / 4 ≤ 4 * z / p := by rw [le_div_iff₀ hpp]; linarith
    have hx2 : 4 * z / p ≤ (k : ℕ) * (εZ : ℝ) + 3 * w k / 4 := by rw [div_le_iff₀ hpp]; linarith
    have hpz : psi N p (z : ZMod p) = ((4 * z / p : ℝ) : AddCircle N) := by
      rw [psi_int, hN4]; congr 1; ring
    obtain ⟨s0, s1, s2⟩ := hsatY
    fin_cases q
    · obtain ⟨b, hb, c, hc, he⟩ := s0 _ hz
      apply hmar k _ hx1 hx2 _ (hthick 1 b hb) _ (hthick 2 c hc)
      rw [← hpz, ← map_add, ← map_add, he, map_zero]
    · obtain ⟨a, ha, c, hc, he⟩ := s1 _ hz
      apply hmar k _ hx1 hx2 _ (hthick 0 a ha) _ (hthick 2 c hc)
      rw [← hpz, ← map_add, ← map_add, show (z : ZMod p) + a + c = a + z + c by ring, he, map_zero]
    · obtain ⟨a, ha, b, hb, he⟩ := s2 _ hz
      apply hmar k _ hx1 hx2 _ (hthick 0 a ha) _ (hthick 1 b hb)
      rw [← hpz, ← map_add, ← map_add, show (z : ZMod p) + a + b = a + b + z by ring, he, map_zero]
  exact CloseData.false
    { Y := Y
      ε := εZ
      w := w
      δ := δ
      hε := hε
      wpos := hw
      wsum := hwsum
      wneg := hwneg
      δpos := hδ
      δsmall := hδw
      δsep := hδs
      pbig := hp2
      adm := admissible_aff lam hlam t X ht adm
      r2 := by rw [trioR_aff lam hlam t X]; exact r2
      near := hnear'
      dense0 := fun q k => hdense q _ (hd0 q k)
      dense1 := fun q k => hdense q _ (hd1 q k)
      full := hfull }

/-! ### §8 -/

section Final

variable {F : FailSeq}

lemma eventually_r_ge (M : CircleModel F) (hα : M.α = 1 / 4) : ∀ᶠ n in Uf, 2 ≤ F.r n := by
  have h1 : ∀ᶠ n in Uf, (1 / 8 : ℝ) < ((F.r n : ℝ) + 3) / F.p n :=
    M.ratio.eventually (lt_mem_nhds (by rw [hα]; norm_num))
  filter_upwards [h1, eventually_p_ge 40] with n hn hp
  have hp' : (40 : ℝ) ≤ F.p n := by exact_mod_cast hp
  have hpp : (0 : ℝ) < F.p n := by linarith
  rw [lt_div_iff₀ hpp] at hn
  have : (2 : ℝ) < F.r n := by linarith
  exact_mod_cast this.le

lemma ivx {refl : Bool} {S T : Set (AddCircle N)} (h : S ⊆ T) :
    (if refl then -S else S) ⊆ (if refl then -T else T) := by
  cases refl
  · simpa using h
  · simpa using Set.neg_subset_neg.2 h

lemma isOpen_ivx {refl : Bool} {T : Set (AddCircle N)} (h : IsOpen T) :
    IsOpen (if refl then -T else T) := by
  cases refl
  · simpa using h
  · simpa using h.neg

lemma mem_ivx {refl : Bool} {S : Set (AddCircle N)} {x : AddCircle N} (h : x ∈ S) :
    sgn refl x ∈ (if refl then -S else S) := by
  cases refl
  · simpa [sgn] using h
  · simpa [sgn] using h

/-- **§8** (`not_three_translates`), with the named hypothesis that the trios of `F` are saturated
(finding 3) -/
theorem not_three_translates' (M : CircleModel F) (hα : M.α = 1 / 4) (hS : NoSemicircles M)
    (hsat : ∀ n, @TrioSat (F.p n) (F.fact n) (F.A n) (F.B n) (F.C n)) :
    ¬ (M.cnt 0 = 3 ∧ M.cnt 1 = 3 ∧ M.cnt 2 = 3 ∧
      (∃ t : AddCircle M.N, M.A 1 = t +ᵥ M.A 0) ∧ ∃ t : AddCircle M.N, M.A 2 = t +ᵥ M.A 0) := by
  rintro ⟨h0, h1, h2, ⟨t1, ht1⟩, ⟨t2, ht2⟩⟩
  haveI : Fact (0 < M.N) := ⟨M.Npos⟩
  have hN4 := N_eq_four M hα
  have hcnt : ∀ i, M.cnt i = 3 := fun i => by fin_cases i <;> assumption
  obtain ⟨refl, u, ε, w, hε, hw, hwsum, hu, hA⟩ := translates_normal M hα hcnt ![0, t1, t2]
    (fun i => by fin_cases i <;> simp [ht1, ht2])
  have hav := avoid_norm M refl u ε w hu hA
  obtain ⟨hw1, hw2⟩ := widths hN4 ε w hε hw hwsum hav
  have hstar := wstar M hα hS refl u ε w hε hA
  have hcov := cover_negE hN4 ε w hε hw hwsum hw1 hw2 hstar
  have hK := traces_eq M refl u ε w hu hA hcov
  obtain ⟨δ0, hδ0, hmar⟩ := margin hε hw hav
  obtain ⟨εZ, hεZ, rfl⟩ : ∃ εZ : ℤ, (εZ = 1 ∨ εZ = -1) ∧ (εZ : ℝ) = ε := by
    rcases hε with h | h
    · exact ⟨1, Or.inl rfl, by simp [h]⟩
    · exact ⟨-1, Or.inr rfl, by simp [h]⟩
  -- the widths
  have hwlt : ∀ k, w k < 1 := fun k => by
    have := hw 0; have := hw 1; have := hw 2
    fin_cases k <;> simp <;> linarith
  set wm := min (min (w 0) (w 1)) (w 2)
  set wm' := min (min (1 - w 0) (1 - w 1)) (1 - w 2)
  have hwm : ∀ k, wm ≤ w k := fun k => by
    fin_cases k
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  have hwm' : ∀ k, wm' ≤ 1 - w k := fun k => by
    fin_cases k
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  have hwm0 : 0 < wm := lt_min (lt_min (hw 0) (hw 1)) (hw 2)
  have hwm'0 : 0 < wm' := lt_min (lt_min (by linarith [hwlt 0]) (by linarith [hwlt 1]))
    (by linarith [hwlt 2])
  set δ := min (min δ0 (wm / 16)) (wm' / 8)
  have hδ : 0 < δ := lt_min (lt_min hδ0 (by positivity)) (by positivity)
  have hδ0' : δ ≤ δ0 := (min_le_left _ _).trans (min_le_left _ _)
  have hδw : ∀ k, 16 * δ ≤ w k := fun k => by
    have h' : δ ≤ wm / 16 := (min_le_left _ _).trans (min_le_right _ _)
    linarith [hwm k]
  have hδs : ∀ k, 4 * δ < 1 - w k := fun k => by
    have h' : δ ≤ wm' / 8 := min_le_right _ _
    linarith [hwm' k]
  -- the open sets
  set So := if refl then -Eopen M.N εZ w δ else Eopen M.N εZ w δ
  set O0 : Fin 3 → Set (AddCircle M.N) := fun k => oarc M.N ((k : ℕ) * εZ - δ / 4) (δ / 2)
  set O1 : Fin 3 → Set (AddCircle M.N) := fun k => oarc M.N ((k : ℕ) * εZ + w k - δ / 4) (δ / 2)
  have hKS : ∀ q, M.K q = u q +ᵥ (if refl then -Enorm M.N εZ w else Enorm M.N εZ w) :=
    fun q => (hK q).trans (hA q)
  have hleft : ∀ k : Fin 3, (((k : ℕ) * (εZ : ℝ) : ℝ) : AddCircle M.N) ∈ Enorm M.N εZ w := fun k => by
    have := hw k
    fin_cases k
    · exact Enorm_arc0 _ w (by simpa using mem_arc_self (N := M.N) 0 _ this.le)
    · exact Enorm_arc1 _ w (by simpa using mem_arc_self (N := M.N) (εZ : ℝ) _ this.le)
    · exact Enorm_arc2 _ w (by
        have := mem_arc_self (N := M.N) (2 * (εZ : ℝ)) _ this.le
        simpa [show ((2 : Fin 3) : ℕ) = 2 from rfl] using this)
  have hright : ∀ k : Fin 3, (((k : ℕ) * (εZ : ℝ) + w k : ℝ) : AddCircle M.N) ∈ Enorm M.N εZ w :=
    fun k => by
    have := hw k
    have e : ∀ c : ℝ, ((c + w k : ℝ) : AddCircle M.N) ∈ arc M.N c (w k) :=
      fun c => ⟨c + w k, ⟨by linarith, le_rfl⟩, rfl⟩
    fin_cases k
    · exact Enorm_arc0 _ w (by simpa using e 0)
    · exact Enorm_arc1 _ w (by simpa using e (εZ : ℝ))
    · exact Enorm_arc2 _ w (by simpa [show ((2 : Fin 3) : ℕ) = 2 from rfl] using e (2 * (εZ : ℝ)))
  have ev : ∀ᶠ n in Uf, (∀ q, ∀ x ∈ F.X q n, gimg M n x ∈ u q +ᵥ So) ∧
      (∀ q k, ∃ x ∈ F.X q n, gimg M n x ∈ u q +ᵥ (if refl then -O0 k else O0 k)) ∧
      (∀ q k, ∃ x ∈ F.X q n, gimg M n x ∈ u q +ᵥ (if refl then -O1 k else O1 k)) ∧
      M.kfreq n ≠ 0 ∧ ⌈16 / δ + 64 / wm⌉₊ ≤ F.p n ∧ 2 ≤ F.r n := by
    refine (Filter.eventually_all.2 fun q => haus_in M q ((isOpen_ivx (isOpen_Eopen _ w δ)).vadd _)
      (by rw [hKS q]; exact Set.vadd_set_mono (ivx (E_sub_Eopen hδ)))).and
      ((Filter.eventually_all.2 fun q => Filter.eventually_all.2 fun k => haus_meet M q
        ((isOpen_ivx (isOpen_oarc _ _)).vadd _) ?_).and
      ((Filter.eventually_all.2 fun q => Filter.eventually_all.2 fun k => haus_meet M q
        ((isOpen_ivx (isOpen_oarc _ _)).vadd _) ?_).and
      (M.kfreq_ne.and ((eventually_p_ge _).and (eventually_r_ge M hα)))))
    · refine ⟨u q + sgn refl (((k : ℕ) * (εZ : ℝ) : ℝ) : AddCircle M.N), ⟨_, mem_ivx
        (mem_oarc_of (by linarith) (by linarith)), rfl⟩, ?_⟩
      rw [hKS q]; exact ⟨_, mem_ivx (hleft k), rfl⟩
    · refine ⟨u q + sgn refl (((k : ℕ) * (εZ : ℝ) + w k : ℝ) : AddCircle M.N), ⟨_, mem_ivx
        (mem_oarc_of (by linarith) (by linarith)), rfl⟩, ?_⟩
      rw [hKS q]; exact ⟨_, mem_ivx (hright k), rfl⟩
  obtain ⟨n, hn1, hn2, hn3, hn4, hn5, hn6⟩ := ev.exists
  letI := F.fact n
  have hP : (16 / δ + 64 / wm : ℝ) ≤ F.p n := (Nat.le_ceil _).trans (by exact_mod_cast hn5)
  have hp1 : 16 ≤ δ * F.p n := by
    have : 16 / δ ≤ F.p n := by linarith [show 0 ≤ 64 / wm by positivity]
    rw [div_le_iff₀ hδ] at this; linarith
  have hp2 : ∀ k, 64 ≤ w k * F.p n := fun k => by
    have : 64 / wm ≤ F.p n := by linarith [show 0 ≤ 16 / δ by positivity]
    rw [div_le_iff₀ hwm0] at this
    have hpp : (0 : ℝ) ≤ F.p n := Nat.cast_nonneg _
    nlinarith [hwm k]
  exact close_at hN4 (fun q => F.X q n) (F.extremal n).bad.1 (hsat n) hn6 (M.kfreq n) hn4 εZ hεZ w hw
    hwsum (fun h => by obtain ⟨a, b⟩ := hw2 (by rw [h]; norm_num); constructor <;> linarith)
    refl u hu δ hδ hδw hδs (fun k x h1 h2 y hy z hz => hmar δ hδ.le hδ0' k x h1 h2 y hy z hz)
    hp1 hp2 hn1 hn2 hn3

end Final

end BridgePlan.Contact

namespace BridgePlan.Contact

variable {F : FailSeq}

/-- **9.5** (`at_four`) with the named hypotheses of this block: the trace pair bound for every pair
of cores (finding 2) and saturation of the trios of `F` (finding 3) -/
theorem at_four_full (hQ : QuarterTheoremSmall) (M : CircleModel F) (hα : M.α = 1 / 4)
    (hS : NoSemicircles M) (hP : ∀ i j : Fin 3, i ≠ j → PairOne M i j)
    (hsat : ∀ n, @TrioSat (F.p n) (F.fact n) (F.A n) (F.B n) (F.C n)) : False :=
  at_four_pair hQ M hα hS hP (not_three_translates' M hα hS hsat)

end BridgePlan.Contact
