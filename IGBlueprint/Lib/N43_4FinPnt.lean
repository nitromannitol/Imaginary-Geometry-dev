import IGBlueprint.Lib.N43_4FinShp
import IGBlueprint.Lib.N43_4FinTre

/-!
# Node 43.4: a full arm misses a given real point, from 43.3
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint IGBlueprint.Lib.N34_5Fin

/-- **A full arm misses a given real point**, from 43.3. -/
theorem pointStep (h43 : N43_3Fin.Statement N43_3Fin.flip) : PointStep := by
  intro K w s z y hK hw hz
  obtain ⟨f, p, q, hf⟩ := exists_strip
  have h1 := (h43 K w dWin p q f z {y} hK hw hz bounded_disc hf).2.2.2.2
  rw [← N43_3Fin.unsigned_field] at h1
  filter_upwards [ae_of_ae_map N7_1F.measurable_neg_fld.aemeasurable h1] with h hh hmem
  obtain ⟨⟨-, -, -, -, -, a5⟩, -⟩ := hh s
  have e : atLabel K w z (-h) = N43_3Fin.inp K w z h := by unfold atLabel N43_3Fin.inp; rw [neg_neg]
  rw [e] at a5
  exact disjoint_left.1 a5 hmem (.inr ⟨y, by simp, rfl⟩)

end IGBlueprint.Lib.N43_4Fin
