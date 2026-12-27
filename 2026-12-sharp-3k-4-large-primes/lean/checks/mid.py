from pathlib import Path
d=Path('/workspace/scratch/circlecheck')
s=(d/'Circle.lean').read_text()
cs=Path('P/Corollaries/Circle.lean').read_text()
s=s[:s.index('namespace Sampling')]
s='''import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Data.Nat.Prime.Infinite
'''+s.replace('open Set Pointwise','open Set Pointwise MeasureTheory')
s+='''\nopen MeasureTheory
variable {μ : Measure UnitAddCircle}
variable [IsFiniteMeasure μ]
variable [Measure.InnerRegularCompactLTTop μ]
variable [BorelSpace UnitAddCircle]
'''
br=Path('P/Bridge/Statement.lean').read_text()
s=s.replace('namespace CirclePlan','namespace BridgePlan\n'+br[br.index('def LargePrimeTheorem'):].split('/--')[0]+'\nend BridgePlan\nnamespace CirclePlan')
s+=cs[cs.index('namespace Sampling'):cs.index('/-- For a set of positive')]
s=s.replace('private lemma measure_cells','''variable (volume_arc : ∀ c ℓ : ℝ, 0 ≤ ℓ → ℓ < 1 → volume (arc 1 c ℓ) = ENNReal.ofReal ℓ)
include volume_arc in
private lemma measure_cells''')
s=s.replace('/-- The reverse estimate','''variable (unit_volume : volume (Set.univ : Set 𝕋) = 1)
include volume_arc unit_volume
/-- The reverse estimate''')
s=s.replace('simp [Measure.real]','simp [Measure.real,unit_volume]')
s=s.replace('(measure_cells ','(measure_cells volume_arc ').replace('(card_bound ','(card_bound volume_arc unit_volume ')
s=s.replace(':= sample_sum A B',':= sample_sum volume_arc unit_volume A B').replace(':= sample_size p A',':= sample_size volume_arc unit_volume p A').replace('exact sample_size p B','exact sample_size volume_arc unit_volume p B')
s=s.replace('open Classical in\nprivate def sample','omit volume_arc unit_volume\nopen Classical in\nprivate def sample')
s=s.replace('private lemma sample_size','include volume_arc unit_volume\nprivate lemma sample_size')
s=s.replace('section Progressions','section Progressions')
s=s.replace('/-- The conclusion for every', 'variable (volume_arc : ∀ c ℓ : ℝ, 0 ≤ ℓ → ℓ < 1 → μ (arc 1 c ℓ) = ENNReal.ofReal ℓ) (unit_volume : μ (Set.univ : Set 𝕋) = 1)\ninclude volume_arc unit_volume\n/-- The conclusion for every')
import re
s=re.sub(r'\bvolume\b','μ',s)
s+='\nopen scoped Topology\n'
s+=cs[cs.index('/-- For a set of positive'):cs.index('open BridgePlan')]
s=re.sub(r'\bvolume\b','μ',s)
s=s.replace('private lemma bounded','variable (steinhaus : ∀ A : Set 𝕋, MeasurableSet A → 0 < μ A → A - A ∈ 𝓝 (0 : 𝕋))\ninclude steinhaus\nprivate lemma bounded')
s=s.replace('Measure.sub_mem_nhds_zero_of_addHaar_pos μ A', 'steinhaus A')
s=s.replace(':= bounded hA hpos',':= bounded volume_arc unit_volume steinhaus hA hpos')
s=s.replace('closed_exists (fun','closed_exists volume_arc unit_volume steinhaus (fun')
s=s.replace('(closed_width _)','(closed_width volume_arc unit_volume steinhaus _)')
s=s.replace('private lemma unitEqual', 'variable (volume_arc : ∀ c ℓ : ℝ, 0 ≤ ℓ → ℓ < 1 → μ (arc 1 c ℓ) = ENNReal.ofReal ℓ) (unit_volume : μ (Set.univ : Set UnitAddCircle) = 1) (steinhaus : ∀ A : Set UnitAddCircle, MeasurableSet A → 0 < μ A → A - A ∈ 𝓝 (0 : UnitAddCircle))\ninclude volume_arc unit_volume steinhaus\nprivate lemma unitEqual')
s=s.replace('Sampling.exact_width (by', 'Sampling.exact_width volume_arc unit_volume steinhaus (by')
s=s.replace('Sampling.approximate hP','Sampling.approximate volume_arc unit_volume hP')
s=s.replace('end Sampling','end Sampling\nopen scoped Topology')
s=s.replace('/-- For a set of positive','/- For a set of positive').replace('/-- Equal-mass inverse','/- Equal-mass inverse')
s+='\nend CirclePlan\n'
(d/'Mid.lean').write_text(s)
