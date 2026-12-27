import P.S3.Mult17GVanishC
import P.S3.Mult17GBlockA
import P.S45.BranchLibPt
import P.S45.BranchLibTrans

/-!
# S3/Mult17GJoin — the final join: `GraphPointwise` from `RootAll` and the chart inputs

`graphPointwise_of_rootAll_chart`: `S3.M17.GraphPointwise` (hence B3.17(b), `multOneDelta_of_pointwise`) from
* `RootAll` ((R) everywhere; proved by continuation from the seed) for every graph eigenform orbit;
* the chart input `GraphChartInputGP`: for each datum a focal chart `G` with separation, the eigenform chart
  `Circle.S45.G16.GraphChartAt` on it, the projected equations vanishing on its graph, and
  `ProjTransversal` (`Circle.S45.projTransversal` proves it for an irreducible projected equation of `G`);
* the named inputs of the tangency proof (`HolFDeriv`, `GaussLinearFibre`, `UnitaryRankBound`, `StripTheorem`,
  claim (4) `bDs = bEs`).
The open set of points is `C.U'` of a `ChartOpen` (`Circle.S45.exists_chartOpen`, Φ = good point ∧ transversality);
(a) + continuity: `ptSplit_chart`, `ptEigenCont_chart`; (c): `ptTransversal_chart`; (b): `ptVanish_spread`;
(i): `ptEigenRoot_of_rootAll`; the glue: `graphPointwise_of_chart` (`glue_ii`).
-/

open Matrix Circle Filter Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace S3.M17

open S3.O15 S3.GPt

variable {m₁ m₂ m₃ : ℕ}

/-- **the chart input** -/
def GraphChartInputGP : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ sℓ, GraphPolar MM.T S3.Rsp ED sℓ →
      ∃ (G : FocalChart m₁ m₂ m₃) (Δ : Set (Fin ED.n)), IsFocalChart MM.T S3.Rsp G ∧ Sep G ∧
        Circle.S45.G16.GraphChartAt MM.T G ED Δ ∧
        (∀ (l : Fin 3) t v, G.Pt t v → Fev MM.T t (S3.f l) (G.y t v) = 0) ∧
        ∀ l : Fin 3, Circle.S45.BranchLib.ProjTransversal G MM.T (S3.f l) l

/-- `RootAll` for every graph eigenform -/
def RootAllInput : Prop :=
  ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
    (∀ s, 1 ≤ ED.d s) → ∀ sℓ, GraphPolar MM.T S3.Rsp ED sℓ → RootAll MM S3 ED sℓ

theorem listSum_eVec_one (hn : Nonempty3 m₁ m₂ m₃) (l : Fin 3) :
    listSum l (eVec l : Idx m₁ m₂ m₃ → ℂ) = 1 := by
  fin_cases l
  · exact sum_eVec (a₀ := Sum.inl ⟨0, hn.h₁⟩) rfl
  · exact sum_eVec (a₀ := Sum.inr (Sum.inl ⟨0, hn.h₂⟩)) rfl
  · exact sum_eVec (a₀ := Sum.inr (Sum.inr ⟨0, hn.h₃⟩)) rfl

/-- an index of each list -/
def eIdx (hn : Nonempty3 m₁ m₂ m₃) : Fin 3 → Idx m₁ m₂ m₃ := fun i =>
  match i with
  | 0 => Sum.inl ⟨0, hn.h₁⟩
  | 1 => Sum.inr (Sum.inl ⟨0, hn.h₂⟩)
  | 2 => Sum.inr (Sum.inr ⟨0, hn.h₃⟩)

theorem listOf_eIdx (hn : Nonempty3 m₁ m₂ m₃) (i : Fin 3) : listOf (eIdx hn i) = i := by
  fin_cases i <;> rfl

set_option maxHeartbeats 4000000 in
/-- **the final join**: `GraphPointwise` from `RootAll`, the chart input and the tangency named inputs -/
theorem graphPointwise_of_rootAll_chart (hHol : HolFDeriv) (hGauss : GaussLinearFibre) (hU : UnitaryRankBound)
    (hstrip : StripTheorem) (hb4 : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), bDs MM.T = bEs MM.T)
    (hR : RootAllInput) (hC : GraphChartInputGP) : GraphPointwise := by
  refine graphPointwise_of_chart ?_
  intro m₁ m₂ m₃ MM S3 ED hd sℓ hsℓ l
  classical
  have hn := nonempty3_of_MM MM
  obtain ⟨G, Δ, hG, hsep, hGC, hvanG, hPT⟩ := hC MM S3 ED hd sℓ hsℓ
  -- the property of the chart points
  set Φ : ℂ → (Idx m₁ m₂ m₃ → ℂ) → Prop := fun t v =>
    (G.Pt t v ∧ Nonempty (_root_.S3.GoodPt G MM.T t v)) ∧ Circle.S45.BranchLib.TransAt G MM.T (S3.f l) l t v
  have hΦ : Circle.S45.BranchLib.OnGenericSub G Φ := by
    refine Circle.S45.BranchLib.generic_and ?_ (hPT l)
    obtain ⟨c, hc, hpkT⟩ := generic_package_T hHol hU hstrip MM (hb4 MM)
    refine ⟨c, hc, fun x hx hxρ => ?_⟩
    obtain ⟨δ, hδ, hpk⟩ := hpkT S3.Rsp G hG hsep x hx hxρ
    exact ⟨δ, hδ, fun t v h => ⟨(hpk t v h).1, (hpk t v h).2.elim fun Q _ => ⟨Q⟩⟩⟩
  obtain ⟨C⟩ := Circle.S45.exists_chartOpen hG (listSum_eVec_one hn) (listOf_eIdx hn) hGC hΦ
  have hy : ∀ t v, Φ t v → G.y t v ∈ G.H0 MM.T t v := fun t v h =>
    h.1.2.elim fun Q => ⟨Q.y_mem_K, Q.νy⟩
  have hsplit := Circle.S45.BranchLib.ptSplit_chart C hy
  have hcont := Circle.S45.BranchLib.ptEigenCont_chart hG C 0
  refine ⟨C.U', C.H0Sp, C.ySp, C.wSp, C.LvSp 0, C.isOpen_U', C.nonempty_U', hsplit, hcont, ?_, ?_, ?_⟩
  · -- (b)
    intro p hp q hq
    have hq' : Circle.S45.BranchLib.ptOf p ∈ C.U := hp
    set t := C.tt (Circle.S45.BranchLib.ptOf p)
    set v := C.vv (Circle.S45.BranchLib.ptOf p)
    obtain ⟨⟨hPt, ⟨Q⟩⟩, -⟩ := C.hΦ _ hq'
    obtain ⟨q', ⟨hq'K, hq'ν⟩, rfl⟩ := Submodule.mem_map.1 hq
    have hz : p.1 = Complex.exp t := C.hz _ hq'
    obtain ⟨k, hkK, hkν⟩ := Q.hi (fun _ => 1)
    have hv := _root_.S3.VC.ptVanish_spread hHol hGauss hU hstrip MM (hb4 MM) hG hsep l (S3.hf l).1.1 (hvanG l) t v
      hPt ⟨Q.y_mem_K, Q.νy⟩ ⟨k, hkK, by rw [hkν]; exact one_ne_zero⟩ q'
      ⟨(by have := LinearMap.mem_ker.1 hq'K; rwa [Matrix.mulVecLin_apply] at this),
        (by have := LinearMap.mem_ker.1 hq'ν; rwa [nuL_apply] at this)⟩
    rw [hz]
    exact hv
  · -- (c)
    exact Circle.S45.BranchLib.ptTransversal_chart C (S3.f l) l (fun t v h => h.2)
  · -- (i)
    refine ptEigenRoot_of_rootAll hd (hR MM S3 ED hd sℓ hsℓ) hG hsep ?_
    intro P hP
    have hP' : Circle.S45.BranchLib.ptOf P ∈ C.U := hP
    set t := C.tt (Circle.S45.BranchLib.ptOf P)
    set v := C.vv (Circle.S45.BranchLib.ptOf P)
    set wc := C.ww (Circle.S45.BranchLib.ptOf P)
    have hx := C.hx _ hP'
    refine ⟨t, v, wc, C.hPt _ hP', C.hwK _ hP', C.hν _ hP', C.hker _ hP', C.hz _ hP', ?_, ?_, ?_,
      (hcont.2.2 P hP).1⟩
    · funext a
      have := congrFun hx a
      rw [Circle.S45.scl_apply] at this
      exact this
    · funext a
      show Circle.S45.scl MM.T t wc a = _
      rw [Circle.S45.scl_apply]; rfl
    · intro h hh
      refine (hcont.2.2 P hP).2 _ (Submodule.mem_map.2 ⟨h, ⟨?_, ?_⟩, ?_⟩)
      · rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hh.1
      · rw [SetLike.mem_coe, LinearMap.mem_ker, nuL_apply]; exact hh.2
      · funext a; rw [Circle.S45.scl_apply]; rfl

/-- **B3.17(b)** (consumer form) from `RootAll`, the chart input and the tangency named inputs -/
theorem multOneDelta_of_rootAll_chart (hHol : HolFDeriv) (hGauss : GaussLinearFibre) (hU : UnitaryRankBound)
    (hstrip : StripTheorem) (hb4 : ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃), bDs MM.T = bEs MM.T)
    (hR : RootAllInput) (hC : GraphChartInputGP) :
    ∀ {m₁ m₂ m₃ : ℕ} (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (ED : EigenData MM.T),
      (∀ s, 1 ≤ ED.d s) → ∀ sℓ, GraphPolar MM.T S3.Rsp ED sℓ → Orb.MultOneDelta MM S3 ED (orbitFinset ED sℓ) :=
  multOneDelta_of_pointwise (graphPointwise_of_rootAll_chart hHol hGauss hU hstrip hb4 hR hC)

end S3.M17
