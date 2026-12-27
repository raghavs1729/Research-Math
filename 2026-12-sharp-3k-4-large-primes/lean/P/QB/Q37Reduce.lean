import P.QB.Q37Phases

/-!
# QB/Q37Reduce — `QuarterMarkedData.eq3` from generic root rows (Lemma `lem:w3-unmarked`)

`GenericRows` collects what Q35–Q36 and the monodromy of the root covering give at generic full-digit
coefficients of list `l` (paper part w3-roots, Lemmas `lem:w3-inj`, `lem:w3-phases`, and the deck-
transformation step of `lem:w3-unmarked`), in the Laurent convention:
* each phase `P_j` has finitely many nonzero roots, `Q·W/d` of them, and phases have no common root;
* (Q36, last assertion) the rows of `J_X` at all nonzero roots of `P` have common kernel `ℂX`;
* (monodromy) independence of the rows at a set of roots depends only on its phase counts.

`eq3_of_genericRows`: with marked points that are roots of `P`, `Q/(4d)` in each phase, with independent
rows, and the count `2·Q/(4d) + m_l − 1 ≤ Q·W/d`, the conclusion (3) of Q37 holds (rows at the unmarked roots
already have kernel `ℂX`). Proof: `kernel_of_unmarked` (`QB/RowReplace.lean`).
-/

open MvPolynomial Module

noncomputable section

namespace Circle.QB

variable {m₁ m₂ m₃ : ℕ}

/-- nonzero roots of the phase `P_j` -/
def phSet (T : Trio m₁ m₂ m₃) (Q d : ℕ) (F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (j : Fin d)
    (x : Idx m₁ m₂ m₃ → ℤ → ℂ) : Set ℂ :=
  {t | t ≠ 0 ∧ phaseVal T Q d F j x t = 0}

open Classical in
/-- **generic root rows** at coefficients `x` of list `l` (outputs of Q35, Q36 and the monodromy step) -/
structure GenericRows (T : Trio m₁ m₂ m₃) (Q d : ℕ) (f F : MvPolynomial (ZX m₁ m₂ m₃) ℂ) (l : Fin 3)
    (W : ℝ) (x : Idx m₁ m₂ m₃ → ℤ → ℂ) : Prop where
  fin : ∀ j, (phSet T Q d F j x).Finite
  card : ∀ j, ((phSet T Q d F j x).ncard : ℝ) = Q * W / d
  disj : ∀ j j' t, j ≠ j' → t ∈ phSet T Q d F j x → t ∉ phSet T Q d F j' x
  kernel_all : ∀ y : Idx m₁ m₂ m₃ → ℤ → ℂ,
    (∀ t : ℂ, t ≠ 0 → evalAt T Q x t f = 0 →
      ∑ v ∈ Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l),
        evalAt T Q x t (pderiv (some v) f) * evalArr T Q y t v = 0) →
    ∃ c : ℂ, ∀ v, listOf v = l → ∀ u ∈ fullDigits T Q v, y v u = c * x v u
  sym : ∀ S S' : Finset ℂ, (∀ t ∈ S, t ≠ 0 ∧ evalAt T Q x t f = 0) →
    (∀ t ∈ S', t ≠ 0 ∧ evalAt T Q x t f = 0) →
    (∀ j, (S.filter (· ∈ phSet T Q d F j x)).card = (S'.filter (· ∈ phSet T Q d F j x)).card) →
    LinearIndepOn ℂ (rowAt T Q f l x) (S : Set ℂ) → LinearIndepOn ℂ (rowAt T Q f l x) (S' : Set ℂ)

/-- an array whose restriction is a given tuple -/
def extendDV (T : Trio m₁ m₂ m₃) (Q : ℕ) (l : Fin 3) (c : DV T Q l) : Idx m₁ m₂ m₃ → ℤ → ℂ :=
  fun v u => if h : (⟨v, u⟩ : Σ _ : Idx m₁ m₂ m₃, ℤ) ∈ digIdx T Q l then c ⟨_, h⟩ else 0

lemma restr_extendDV (T : Trio m₁ m₂ m₃) (Q : ℕ) (l : Fin 3) (c : DV T Q l) :
    restr T Q l (extendDV T Q l c) = c := by
  funext p
  simp [restr, extendDV, p.2]

lemma mem_digIdx {T : Trio m₁ m₂ m₃} {Q : ℕ} {l : Fin 3} {v : Idx m₁ m₂ m₃} {u : ℤ} :
    (⟨v, u⟩ : Σ _ : Idx m₁ m₂ m₃, ℤ) ∈ digIdx T Q l ↔ listOf v = l ∧ u ∈ fullDigits T Q v := by
  simp [digIdx]

open Classical in
/-- **(3) of Q37 from generic root rows and the marked points** -/
theorem eq3_of_genericRows (T : Trio m₁ m₂ m₃) {Q d : ℕ} (hdQ : d ∣ Q)
    {f F : MvPolynomial (ZX m₁ m₂ m₃) ℂ} {l : Fin 3} (hf : OnlyList l f) {n : ℕ}
    (hn : ∀ c ∈ f.support, (∑ a : Idx m₁ m₂ m₃, c (some a)) = n) (h7 : CoverRel d f F) {W : ℝ}
    {x : Idx m₁ m₂ m₃ → ℤ → ℂ} (hG : GenericRows T Q d f F l W x)
    {R : ℕ} (tm : Fin R → ℂ) (hinj : Function.Injective tm) (hne : ∀ ξ, tm ξ ≠ 0)
    (heq2 : ∀ ξ, evalAt T Q x (tm ξ) f = 0)
    (hmind : LinearIndepOn ℂ (rowAt T Q f l x) ((Finset.univ.image tm : Finset ℂ) : Set ℂ))
    {a N : ℕ} (hmc : ∀ j, (Finset.univ.filter (fun ξ => tm ξ ∈ phSet T Q d F j x)).card = a)
    (hN : ∀ j, (phSet T Q d F j x).ncard = N)
    (hxne : restr T Q l x ≠ 0) (hm : 1 ≤ mL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l)
    (hdim : finrank ℂ (DV T Q l) ≤ R + mL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l)
    (hcount : 2 * a + (mL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l - 1) ≤ N) :
    ∀ y : Idx m₁ m₂ m₃ → ℤ → ℂ, (∀ v, listOf v ≠ l → ∀ u, y v u = 0) →
      (∀ t : ℂ, t ≠ 0 → evalAt T Q x t f = 0 → t ∉ Set.range tm →
        ∑ v ∈ Finset.univ.filter (fun v : Idx m₁ m₂ m₃ => listOf v = l),
          evalAt T Q x t (pderiv (some v) f) * evalArr T Q y t v = 0) →
      ∃ c : ℂ, ∀ v, listOf v = l → ∀ u ∈ fullDigits T Q v, y v u = c * x v u := by
  intro y _ hy
  -- the finset of nonzero roots of `P`
  set rs : Finset ℂ := Finset.univ.biUnion fun j => (hG.fin j).toFinset with hrs
  have mem_rs : ∀ t, t ∈ rs ↔ t ≠ 0 ∧ evalAt T Q x t f = 0 := by
    intro t
    simp only [hrs, Finset.mem_biUnion, Finset.mem_univ, true_and, Set.Finite.mem_toFinset, phSet,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, ht, hj⟩
      exact ⟨ht, (cover_root_iff T hdQ h7 x ht).2 ⟨j, hj⟩⟩
    · rintro ⟨ht, h0⟩
      obtain ⟨j, hj⟩ := (cover_root_iff T hdQ h7 x ht).1 h0
      exact ⟨j, ht, hj⟩
  -- the phase map
  let ph : ℂ → Option (Fin d) := fun t =>
    if h : ∃ j, t ∈ phSet T Q d F j x then some (Classical.choose h) else none
  have ph_eq : ∀ t j, t ∈ phSet T Q d F j x → ph t = some j := by
    intro t j ht
    have h : ∃ j, t ∈ phSet T Q d F j x := ⟨j, ht⟩
    simp only [ph, dite_eq_left h, Option.some.injEq]
    by_contra hne'
    exact hG.disj _ _ t hne' (Classical.choose_spec h) ht
  have ph_some : ∀ t ∈ rs, ∃ j, t ∈ phSet T Q d F j x := by
    intro t ht
    obtain ⟨ht0, h0⟩ := (mem_rs t).1 ht
    obtain ⟨j, hj⟩ := (cover_root_iff T hdQ h7 x ht0).1 h0
    exact ⟨j, ht0, hj⟩
  have filt : ∀ S : Finset ℂ, S ⊆ rs → ∀ j,
      S.filter (ph · = some j) = S.filter (· ∈ phSet T Q d F j x) := by
    intro S hS j
    refine Finset.filter_congr fun t ht => ?_
    constructor
    · intro h
      obtain ⟨j', hj'⟩ := ph_some t (hS ht)
      rw [ph_eq t j' hj'] at h
      cases h; exact hj'
    · exact ph_eq t j
  have filt_rs : ∀ j, rs.filter (· ∈ phSet T Q d F j x) = (hG.fin j).toFinset := by
    intro j
    ext t
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨(mem_rs t).2 ⟨h.1, (cover_root_iff T hdQ h7 x h.1).2 ⟨j, h.2⟩⟩, h⟩
  -- the marked set
  set M : Finset ℂ := Finset.univ.image tm with hM
  have hMrs : M ⊆ rs := by
    intro t ht
    obtain ⟨ξ, -, rfl⟩ := Finset.mem_image.1 ht
    exact (mem_rs _).2 ⟨hne ξ, heq2 ξ⟩
  have hMcard : M.card = R := by
    rw [hM, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hMfilt : ∀ j, (M.filter (· ∈ phSet T Q d F j x)).card = a := by
    intro j
    rw [← hmc j, hM, Finset.filter_image, Finset.card_image_of_injective _ hinj]
  -- apply the replacement lemma
  have key := kernel_of_unmarked (V := DV T Q l) (rowAt T Q f l x) rs M ph (restr T Q l x) hxne
    (mL (m₁ := m₁) (m₂ := m₂) (m₃ := m₃) l - 1) (by rw [hMcard]; omega) hMrs hmind
    (fun t ht => by rw [row_self T Q hf hn, ((mem_rs t).1 ht).2, mul_zero])
    (fun c hc => by
      obtain ⟨a', ha'⟩ := hG.kernel_all (extendDV T Q l c) fun t ht0 h0 => by
        rw [← row_restr, restr_extendDV]; exact hc t ((mem_rs t).2 ⟨ht0, h0⟩)
      refine ⟨a', funext fun p => ?_⟩
      have hp := mem_digIdx.1 p.2
      have := ha' p.1.1 hp.1 p.1.2 hp.2
      rw [← restr_extendDV T Q l c]
      simpa [restr] using this)
    (fun S S' hS hS' hc hind => hG.sym S S' (fun t ht => (mem_rs t).1 (hS ht))
      (fun t ht => (mem_rs t).1 (hS' ht))
      (fun j => by rw [← filt S hS, ← filt S' hS']; exact hc (some j)) hind)
    (by
      rintro k ⟨t, ht, rfl⟩
      obtain ⟨j, hj⟩ := ph_some t ht
      have hsd : (rs \ M).filter (· ∈ phSet T Q d F j x) =
          rs.filter (· ∈ phSet T Q d F j x) \ M.filter (· ∈ phSet T Q d F j x) := by
        ext t; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
      rw [ph_eq t j hj, filt M hMrs, filt (rs \ M) Finset.sdiff_subset, hMfilt,
        hsd, Finset.card_sdiff_of_subset
          (Finset.filter_subset_filter _ hMrs), filt_rs, hMfilt, ← Set.ncard_eq_toFinset_card _ (hG.fin j),
        hN j]
      omega)
  obtain ⟨c, hc⟩ := key (restr T Q l y) fun t ht => by
    obtain ⟨htrs, htM⟩ := Finset.mem_sdiff.1 ht
    obtain ⟨ht0, h0⟩ := (mem_rs t).1 htrs
    rw [row_restr]
    refine hy t ht0 h0 ?_
    rintro ⟨ξ, rfl⟩
    exact htM (Finset.mem_image_of_mem tm (Finset.mem_univ ξ))
  refine ⟨c, fun v hv u hu => ?_⟩
  have := congrFun hc ⟨⟨v, u⟩, mem_digIdx.2 ⟨hv, hu⟩⟩
  simpa [restr] using this

end Circle.QB
