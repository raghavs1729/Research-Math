import P.S45.PtSubCover
import P.S45.Pt2Graph

/-!
# S45/Pt3Split — `ListSplit` from a holomorphic right inverse of the graph parameter at fixed `z`

On a `ChartOpen` whose time `tt` depends on `z` only, whose parameter `vv` is zero-sum and has, at fixed `z`, a
holomorphic right inverse on zero-sum parameters, and whose conormal `ν_i` depends only on the list-`i` part of
the parameter, the field of normalized conormals has the listwise product structure `ListSplit` on every open
`V ⊆ U`: `σ q = P' (v_i(q), v⁰_j, v⁰_l)`.
-/

open Matrix Filter Topology

noncomputable section

namespace Circle

namespace S45

/-- **`ListSplit` from a holomorphic right inverse of the graph parameter at fixed `z`** -/
theorem listSplit_of_rightInv {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
    {e : Fin 3 → Idx m₁ m₂ m₃} {ED : EigenData T} {Δ : Set (Fin ED.n)}
    {Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop} (C : ChartOpen T G e ED Δ Φ)
    -- `tt` depends on `z` only
    (htz : ∀ p ∈ C.U, ∀ q ∈ C.U, p none = q none → C.tt p = C.tt q)
    -- the right inverse of `vv` at fixed `z`
    (hinv : ∀ p ∈ C.U, ∃ ε > 0, ∃ P' : (Idx m₁ m₂ m₃ → ℂ) → (ZX m₁ m₂ m₃ → ℂ),
      DifferentiableOn ℂ P' (Metric.ball (C.vv p) ε) ∧ P' (C.vv p) = p ∧
      ∀ v' ∈ Metric.ball (C.vv p) ε, (∀ l, listSum l v' = 0) →
        P' v' ∈ C.U ∧ P' v' none = p none ∧ C.vv (P' v') = v')
    -- the chart parameters are zero-sum
    (hzs : ∀ p ∈ C.U, ∀ l, listSum l (C.vv p) = 0)
    -- the conormal `ν_i` depends only on the list-`i` part of `v`
    (hsep : ∀ (t : ℂ) (v v' : Idx m₁ m₂ m₃ → ℂ) (i : Fin 3), G.Pt t v → G.Pt t v' →
      (∀ a, listOf a = i → v a = v' a) → ∀ z, G.nu t v z i = G.nu t v' z i)
    {V : Set (ZX m₁ m₂ m₃ → ℂ)} (hVo : IsOpen V) (hV : V ⊆ C.U) :
    ListSplit V (fun q => nuPt G T (C.tt q) (C.vv q) e) := by
  intro p hp i
  have hpU : p ∈ C.U := hV hp
  obtain ⟨ε, hε, P', hP'd, hP'p, hP'⟩ := hinv p hpU
  set mix : (Idx m₁ m₂ m₃ → ℂ) → (Idx m₁ m₂ m₃ → ℂ) :=
    fun v a => if listOf a = i then v a else C.vv p a with hmix
  have hmixp : mix (C.vv p) = C.vv p := by
    funext a; simp only [hmix]; split_ifs <;> rfl
  have hmixd : ∀ v, DifferentiableAt ℂ mix v := by
    intro v
    rw [differentiableAt_pi]
    intro a
    by_cases ha : listOf a = i
    · simp only [hmix, ha, ite_true]; exact differentiableAt_apply a v
    · simp only [hmix, ha, ite_false]; exact differentiableAt_const _
  have hvvd : DifferentiableAt ℂ C.vv p := (C.dvv p hpU).differentiableAt (C.isOpen.mem_nhds hpU)
  have hmvd : DifferentiableAt ℂ (fun q => mix (C.vv q)) p :=
    DifferentiableAt.comp (g := mix) (f := C.vv) p (hmixd _) hvvd
  have hP'at : DifferentiableAt ℂ P' (mix (C.vv p)) := by
    rw [hmixp]
    exact (hP'd _ (Metric.mem_ball_self hε)).differentiableAt (Metric.ball_mem_nhds _ hε)
  have hσd : DifferentiableAt ℂ (fun q => P' (mix (C.vv q))) p :=
    DifferentiableAt.comp (g := P') (f := fun q => mix (C.vv q)) p hP'at hmvd
  have hσp : P' (mix (C.vv p)) = p := by rw [hmixp, hP'p]
  refine ⟨fun q => P' (mix (C.vv q)), hσp, hσd, ?_⟩
  have h1 : ∀ᶠ q in 𝓝 p, q ∈ V := hVo.mem_nhds hp
  have h2 : ∀ᶠ q in 𝓝 p, mix (C.vv q) ∈ Metric.ball (C.vv p) ε := by
    have hc : Tendsto (fun q => mix (C.vv q)) (𝓝 p) (𝓝 (C.vv p)) := by
      have := hmvd.continuousAt.tendsto
      rwa [hmixp] at this
    exact hc.eventually (Metric.ball_mem_nhds _ hε)
  have h3 : ∀ᶠ q in 𝓝 p, P' (mix (C.vv q)) ∈ V := by
    have hc : Tendsto (fun q => P' (mix (C.vv q))) (𝓝 p) (𝓝 p) := by
      have := hσd.continuousAt.tendsto
      rwa [hσp] at this
    exact hc.eventually (hVo.mem_nhds hp)
  filter_upwards [h1, h2, h3] with q hqV hqb hσV hqz
  have hqU : q ∈ C.U := hV hqV
  -- `mix (vv q)` is zero-sum
  have hzsm : ∀ l, listSum l (mix (C.vv q)) = 0 := by
    intro l
    by_cases hl : l = i
    · rw [← hzs q hqU l, G16.listSum_def, G16.listSum_def]
      refine Finset.sum_congr rfl fun a ha => ?_
      have : listOf a = i := by rw [← hl]; exact (Finset.mem_filter.1 ha).2
      simp only [hmix, this, ite_true]
    · rw [← hzs p hpU l, G16.listSum_def, G16.listSum_def]
      refine Finset.sum_congr rfl fun a ha => ?_
      have : ¬ listOf a = i := by rw [(Finset.mem_filter.1 ha).2]; exact hl
      simp only [hmix, this, ite_false]
  obtain ⟨hσU, hσz, hσv⟩ := hP' _ hqb hzsm
  have htσ : C.tt (P' (mix (C.vv q))) = C.tt p := htz _ hσU _ hpU hσz
  have htq : C.tt q = C.tt p := htz _ hqU _ hpU hqz
  have hPtσ : G.Pt (C.tt p) (mix (C.vv q)) := by
    have := C.hPt _ hσU
    rwa [htσ, hσv] at this
  have hPtq : G.Pt (C.tt p) (C.vv q) := by
    have := C.hPt _ hqU
    rwa [htq] at this
  have hPtp : G.Pt (C.tt p) (C.vv p) := C.hPt _ hpU
  refine ⟨hσV, hσz, ?_, ?_⟩
  · have hag : ∀ a, listOf a = i → mix (C.vv q) a = C.vv q a := fun a ha => by
      simp only [hmix, ha, ite_true]
    have hnu := hsep (C.tt p) _ _ i hPtσ hPtq hag
    funext a
    show nuPt G T (C.tt (P' (mix (C.vv q)))) (C.vv (P' (mix (C.vv q)))) e i a = nuPt G T (C.tt q) (C.vv q) e i a
    rw [htσ, hσv, htq]
    simp only [nuPt, cnorm, hnu]
  · intro j hj
    have hag : ∀ a, listOf a = j → mix (C.vv q) a = C.vv p a := fun a ha => by
      have : ¬ listOf a = i := by rw [ha]; exact hj
      simp only [hmix, this, ite_false]
    have hnu := hsep (C.tt p) _ _ j hPtσ hPtp hag
    funext a
    show nuPt G T (C.tt (P' (mix (C.vv q)))) (C.vv (P' (mix (C.vv q)))) e j a = nuPt G T (C.tt p) (C.vv p) e j a
    rw [htσ, hσv]
    simp only [nuPt, cnorm, hnu]

end S45

end Circle

