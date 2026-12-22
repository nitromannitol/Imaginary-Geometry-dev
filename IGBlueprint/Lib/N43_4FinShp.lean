import IGBlueprint.Lib.N34_5FinFra
import IGBlueprint.Lib.N43_3FinLaw
import IGBlueprint.Lib.N43_4FinDefs

/-!
# Node 43.4: the shape of the full arm, from 43.3

43.3 is read in one bounded chart, the unit disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint IGBlueprint.Lib.N34_5Fin

theorem I_mem : Complex.I ∈ H := show 0 < Complex.I.im by simp

/-- A chart of the unit disc. -/
theorem exists_strip : ∃ f : SphereMap, ∃ p q, StripChart f (onSphere dWin) p q := by
  have e : onSphere dWin = disc := by
    show pt '' (interior D) = pt '' D
    rw [show interior D = D from Metric.isOpen_ball.interior_eq]
  refine ⟨rmob Complex.I 1 I_mem one_ne_zero, _, _, ⟨⟨?_, rfl, rfl⟩, (rmob Complex.I 1 I_mem one_ne_zero).injective.injOn⟩⟩
  rw [e]; exact rmob_ext I_mem norm_one one_ne_zero

theorem bounded_disc : Bornology.IsBounded (points dWin) :=
  (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset interior_subset

/-- **The shape of the full arm**, from 43.3. -/
theorem shapeStep (h43 : N43_3Fin.Statement N43_3Fin.flip) : ShapeStep := by
  intro K w s z hK hw hz
  obtain ⟨f, p, q, hf⟩ := exists_strip
  have h1 := (h43 K w dWin p q f z ∅ hK hw hz bounded_disc hf).2.2.2.2
  rw [← N43_3Fin.unsigned_field] at h1
  filter_upwards [ae_of_ae_map N7_1F.measurable_neg_fld.aemeasurable h1] with h hh
  obtain ⟨⟨-, a1, a2, a3, a4, -⟩, -⟩ := hh s
  have e : atLabel K w z (-h) = N43_3Fin.inp K w z h := by unfold atLabel N43_3Fin.inp; rw [neg_neg]
  rw [e] at a1 a2 a3 a4
  exact ⟨a1, a2, a3, a4⟩

end IGBlueprint.Lib.N43_4Fin
