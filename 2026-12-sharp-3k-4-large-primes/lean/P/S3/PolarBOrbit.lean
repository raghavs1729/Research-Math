import P.S3.PolarBAdapt
import P.S3.Orbit15Main

/-!
# S3/PolarBOrbit — adapter to `S3.O15.PolarAllGap`

the files (`P/S3/Orbit15Main.lean` and the 14 new files it imports)
are copied verbatim. `PolarAllAt T Rsp 𝒰` is `PolarIIb T Rsp 𝒰` with the arguments reordered.

* `polarAllAt_of_le`: `PolarIIbH T Rsp` gives `PolarAllAt T Rsp 𝒰` for every `𝒰 ≤ H` (any trio);
* **`polarAllGap_of`**: `PolarAllGap MM Rsp` for a matched minimum with §3 data and `ScalarTest`.
-/

open MvPolynomial Circle

noncomputable section

namespace S3.PB

variable {m₁ m₂ m₃ : ℕ}

theorem polarAllAt_of_le {T : Trio m₁ m₂ m₃} {Rsp : SeparatedResponse m₁ m₂ m₃}
    {𝒰 : Submodule (Kzx m₁ m₂ m₃) (Idx m₁ m₂ m₃ → Kzx m₁ m₂ m₃)} (hU : 𝒰 ≤ Hgen T)
    (hB : PolarIIbH T Rsp) : _root_.S3.O15.PolarAllAt T Rsp 𝒰 :=
  fun Y' hY g hg hs => polarIIb_mono hU hB Y' g hY hg hs

/-- **`PolarAllGap`** -/
theorem polarAllGap_of (MM : MatchedMinimum m₁ m₂ m₃) (S3 : S3Data MM.T) (hsc : MM.T.ScalarTest)
    (Rsp : SeparatedResponse m₁ m₂ m₃) : _root_.S3.O15.PolarAllGap MM Rsp := by
  intro dF L q₀ hq hL η hη
  obtain ⟨Q₁, h⟩ := polarIIb_gap MM S3 hsc Rsp dF L q₀ hq hL η hη
  exact ⟨Q₁, fun Q _ hQ hA hI k hk hg hne Y' hY g hg0 hs => h Q hQ hA hI k hk hg hne Y' g hY hg0 hs⟩

end S3.PB
