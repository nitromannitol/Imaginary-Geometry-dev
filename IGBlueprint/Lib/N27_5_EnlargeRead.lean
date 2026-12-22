import IGBlueprint.CommonGate
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N4_6PullCongr

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

theorem enlarge_read {C : GateChart} {V O : Window} (hv : V ≤ O)
    (hc : C.good V) (k : ℝ) (h : Fld O) :
    C.good O ∧ coordField C.cap C.map C.arg (chi k) (restrictField V h) =
      coordField C.cap C.map C.arg (chi k) h := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc
  refine ⟨⟨h1, h2, h3, h4, h5.mono_right hv, h6, h7, h8⟩, ?_⟩
  unfold coordField
  rw [← N21_2.pullAdd_id_restrict hv h]
  rw [N4_6FieldCompose.pullAdd_comp (U := O) (V := V) (W := C.cap) (f := id) (a := fun _ => 0)
    (g := C.map) (b := fun z => -(chi k) * C.arg z) differentiableOn_id (injOn_id _) hv
    continuousOn_const h3 h4 h5 (continuousOn_const.mul h6.1)]
  refine N4_6FieldRead.pullAdd_congr_on h (fun _ _ => rfl) fun z _ => ?_
  simp
