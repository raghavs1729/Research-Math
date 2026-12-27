import P.S3.PencilNondeg
import P.S3.ChartNormal

/-!
# S3/PencilNondegPt — `PencilNondeg` at a nondegenerate chart point (U3, chart side)

At a chart point with the product structure and `NondegPt` (B3.5: `τ = ρ det(ν, ν, ν)` on `K_y`, `ρ ≠ 0`,
`goodPt_data`), every `w` with `ν(w) ≠ 0` has `τ(t)(w, u₁, u₂) ≠ 0` for two of the kernel vectors dual to `ν`;
with `rank L_t(y) = 2k` and `2r = 2k + 2` this is `PencilNondeg`.
-/

open Matrix Circle

noncomputable section

namespace S3.GPt

variable {m₁ m₂ m₃ : ℕ} {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃} {G : FocalChart m₁ m₂ m₃}
  {t : ℂ} {v : Idx m₁ m₂ m₃ → ℂ}

/-- **U3 at chart points** -/
theorem pencilNondeg_of_nu (hn : Nonempty3 m₁ m₂ m₃) (hG : IsFocalChart T Rsp G) (hsep : Sep G)
    (hpt : G.Pt t v) (hnd : NondegPt T G t v) (hc1 : twoR T = twoK T + 2) {w : Idx m₁ m₂ m₃ → ℂ}
    (hν : G.nu t v w ≠ 0) : PencilNondeg T t (G.y t v) w := by
  obtain ⟨h, hK, hνh, hρ, hrel⟩ := goodPt_data hn hG hsep hpt hnd
  have hrank : (T.Lt t (G.y t v)).rank + 2 = twoR T := by rw [pt_rank hG hpt, hc1]
  obtain ⟨i, hi⟩ : ∃ i, G.nu t v w i ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hν (funext hcon)
  have key : ∀ j k : Fin 3, FocalChart.det3 (G.nu t v w) (Pi.single j 1) (Pi.single k 1) ≠ 0 →
      PencilNondeg T t (G.y t v) w := fun j k hd =>
    pencilNondeg_of_tau T t (G.y t v) w (h j) (h k) hrank (hK j) (hK k) (by
      rw [hrel w (h j) (hK j) (h k) (hK k), hνh, hνh]; exact mul_ne_zero hρ hd)
  fin_cases i
  · exact key 1 2 (by simpa [FocalChart.det3, det_fin_three, Pi.single_apply] using hi)
  · exact key 2 0 (by simpa [FocalChart.det3, det_fin_three, Pi.single_apply] using hi)
  · exact key 0 1 (by simpa [FocalChart.det3, det_fin_three, Pi.single_apply] using hi)

end S3.GPt
