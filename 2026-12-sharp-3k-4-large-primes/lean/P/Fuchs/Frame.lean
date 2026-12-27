import P.Fuchs.Unitarize
import P.Fuchs.Continuation
import P.Fuchs.MaxPrinciple

/-!
# System (3) of unitarytest.md and its unitary frame (B2.3b–c; UNCLEAR U15 (i)–(ii))

One list: starts `x`, ends `y` (`Interlacing x y`), widths `wᵢ = yᵢ − xᵢ`, mass `a = Σ wᵢ`,
`B = w uᵀ` (`u` the row of ones), `H₀ = diag(x) − B⁺`, and system (3)
`z Φ' = (H₀ + z/(z−1) B) Φ`, i.e. `Φ' = sysA z Φ` (unitarytest.md l.45–55).

A `UnitaryFrame x y` packages *everything the maximum-principle argument uses* about a fundamental
solution, after the unitarizing change of basis of piece 3:

* branches `Ψp` on `Im z > 0` and `Ψm` on `Im z < 0` (holomorphic, invertible);
* across every point `s ∈ ℝ ∖ {0,1}`, a holomorphic invertible `Θ s` on a disc that equals `Ψp`
  above and `Ψm · M` below with `M` **unitary** (single-valuedness of `‖P(F)‖`, U15 (ii));
* at `0`, `∞`, `1`: in the logarithmic coordinate `w` (`z = e^w`, resp. `z = 1 + e^w`), the frame is,
  up to a unitary factor, `Fr(w) · C` with `C` constant invertible and `Fr` holomorphic on a
  half-plane, with the growth of the Frobenius bases (l.56–63 and l.124–132): at `0`,
  `|Fr_{iα}| ≤ K e^{Re w (x_α + [α < i])}` (U(0) upper triangular); at `∞`,
  `|Fr_{iα}| ≤ K e^{Re w (y_α − [i < α])}` (V(0) lower triangular); at `1`, `Fr(w) = W(e^w) e^{wB}`
  with `W(0) = 1`, `|W(t) − 1| ≤ K|t|`.

`exists_unitaryFrame` (`FrameExists.lean`) proves that system (3) has such a frame. It is the only place where the ODE is used; the rest of B2.3 uses only the frame.
-/

open Matrix Metric Set

noncomputable section

namespace Fuchs

variable {m : ℕ}

/-- widths `wᵢ = yᵢ − xᵢ` -/
def widths (x y : Fin m → ℝ) : Fin m → ℂ := fun i => ((y i - x i : ℝ) : ℂ)

/-- `B = w uᵀ` -/
def Bmat (x y : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℂ := vecMulVec (widths x y) (fun _ => 1)

/-- `H₀ = diag(x) − B⁺` -/
def H0 (x y : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  diagonal (fun i => (x i : ℂ)) - Matrix.of (fun i j => if i < j then widths x y i else 0)

/-- the coefficient of system (3) written as `Φ' = sysA z Φ` -/
def sysA (x y : Fin m → ℝ) (z : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  z⁻¹ • (H0 x y + (z / (z - 1)) • Bmat x y)

/-- `e^{wB} = 1 + ((e^{aw} − 1)/a) B` (since `B² = aB`) -/
def expB (x y : Fin m → ℝ) (w : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  1 + ((Complex.exp (mass x y * w) - 1) / mass x y) • Bmat x y

/-- The data of a unitary frame of system (3) for one list. -/
structure UnitaryFrame (x y : Fin m → ℝ) where
  Ψp : ℂ → Matrix (Fin m) (Fin m) ℂ
  Ψm : ℂ → Matrix (Fin m) (Fin m) ℂ
  hol_p : ∀ i j, DifferentiableOn ℂ (fun z => Ψp z i j) {z | 0 < z.im}
  hol_m : ∀ i j, DifferentiableOn ℂ (fun z => Ψm z i j) {z | z.im < 0}
  inv_p : ∀ z : ℂ, 0 < z.im → IsUnit (Ψp z).det
  inv_m : ∀ z : ℂ, z.im < 0 → IsUnit (Ψm z).det
  /-- the local holomorphic frame across the real point `s` -/
  Θ : ℝ → ℂ → Matrix (Fin m) (Fin m) ℂ
  rad : ℝ → ℝ
  rad_pos : ∀ s : ℝ, s ≠ 0 → s ≠ 1 → 0 < rad s
  rad_le : ∀ s : ℝ, s ≠ 0 → s ≠ 1 → rad s ≤ |s| ∧ rad s ≤ |s - 1|
  hol_Θ : ∀ s : ℝ, s ≠ 0 → s ≠ 1 → ∀ i j,
    DifferentiableOn ℂ (fun z => Θ s z i j) (ball (s : ℂ) (rad s))
  inv_Θ : ∀ s : ℝ, s ≠ 0 → s ≠ 1 → ∀ z ∈ ball (s : ℂ) (rad s), IsUnit (Θ s z).det
  above : ∀ s : ℝ, s ≠ 0 → s ≠ 1 → ∀ z ∈ ball (s : ℂ) (rad s), 0 < z.im → Θ s z = Ψp z
  below : ∀ s : ℝ, s ≠ 0 → s ≠ 1 → ∃ M ∈ unitaryGroup (Fin m) ℂ,
    ∀ z ∈ ball (s : ℂ) (rad s), z.im < 0 → Θ s z = Ψm z * M
  /-- at `0` -/
  c0 : ℝ
  Fr0 : ℂ → Matrix (Fin m) (Fin m) ℂ
  C0 : Matrix (Fin m) (Fin m) ℂ
  c0_neg : c0 < 0
  hol_Fr0 : ∀ i j, DifferentiableOn ℂ (fun w => Fr0 w i j) {w | w.re < c0}
  growth0 : ∃ K : ℝ, ∀ w : ℂ, w.re < c0 → ∀ i α,
    ‖Fr0 w i α‖ ≤ K * Real.exp (w.re * (x α + if α < i then 1 else 0))
  at0 : ∀ w : ℂ, w.re < c0 → ∃ M ∈ unitaryGroup (Fin m) ℂ,
    (if 0 < (Complex.exp w).im then Ψp (Complex.exp w)
      else if (Complex.exp w).im < 0 then Ψm (Complex.exp w)
      else Θ (Complex.exp w).re (Complex.exp w)) = Fr0 w * C0 * M
  /-- at `∞` -/
  cI : ℝ
  FrI : ℂ → Matrix (Fin m) (Fin m) ℂ
  CI : Matrix (Fin m) (Fin m) ℂ
  cI_pos : 0 < cI
  hol_FrI : ∀ i j, DifferentiableOn ℂ (fun w => FrI w i j) {w | cI < w.re}
  growthI : ∃ K : ℝ, ∀ w : ℂ, cI < w.re → ∀ i α,
    ‖FrI w i α‖ ≤ K * Real.exp (w.re * (y α - if i < α then 1 else 0))
  atI : ∀ w : ℂ, cI < w.re → ∃ M ∈ unitaryGroup (Fin m) ℂ,
    (if 0 < (Complex.exp w).im then Ψp (Complex.exp w)
      else if (Complex.exp w).im < 0 then Ψm (Complex.exp w)
      else Θ (Complex.exp w).re (Complex.exp w)) = FrI w * CI * M
  /-- at `1` -/
  c1 : ℝ
  W1 : ℂ → Matrix (Fin m) (Fin m) ℂ
  C1 : Matrix (Fin m) (Fin m) ℂ
  c1_neg : c1 < 0
  hol_W1 : ∀ i j, DifferentiableOn ℂ (fun t => W1 t i j) (ball 0 (Real.exp c1))
  W1_zero : W1 0 = 1
  W1_lip : ∃ K : ℝ, ∀ t : ℂ, ‖t‖ < Real.exp c1 → ∀ i j, ‖W1 t i j - (1 : Matrix _ _ ℂ) i j‖ ≤ K * ‖t‖
  at1 : ∀ w : ℂ, w.re < c1 → ∃ M ∈ unitaryGroup (Fin m) ℂ,
    (if 0 < (1 + Complex.exp w).im then Ψp (1 + Complex.exp w)
      else if (1 + Complex.exp w).im < 0 then Ψm (1 + Complex.exp w)
      else Θ (1 + Complex.exp w).re (1 + Complex.exp w)) =
        W1 (Complex.exp w) * expB x y w * C1 * M
  inv_C0 : IsUnit C0.det
  inv_CI : IsUnit CI.det
  inv_C1 : IsUnit C1.det

end Fuchs
