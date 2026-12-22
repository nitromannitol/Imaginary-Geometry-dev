import IGBlueprint.CommonGate
import IGBlueprint.Lib.N4_1CorrH
import IGBlueprint.Lib.N21_2FieldSequence

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

theorem restrict_sheet {U O V : Window} (l : Sheet) (p : Seed)
    (ho : l.«over» O) (hu : O ≤ U) (hv : V ≤ O) (h : Fld U) :
    restrictField V (l.field O p h) = l.field V p h := by
  unfold Sheet.field
  rw [N4_1.restrictField_add hv, N21_2.restrictField_trans hv hu, N4_1.restrictField_regular hv]
  have hc : ContinuousOn (l.insertion p) (points O) := by
    have := ho.1.continuousOn
    exact (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn this)).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn this))
  exact hc.locallyIntegrableOn O.isOpen.measurableSet
