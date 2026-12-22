import IGBlueprint.Lib.N27_1RefScale
import IGBlueprint.Lib.N27_1RefNear
import IGBlueprint.Lib.N4_6TestCode
import IGBlueprint.Lib.N25_2FieldMeas
import InteractingSLE.GFF.PushforwardMeas

/-! 27.1: restriction to an observed window only reads the field near it. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open RefLaw RefScale RefNear
open InteractingSLE.Chart (pullField pushTest)

theorem RestrictNear {Ob : Window} {R : Set ℂ} (ho : Ob ≤ hWin) (hs : points Ob ⊆ R) :
    Measurable[nearFld R] (restrictField Ob : Fld hWin → Fld Ob) := by
  letI : MeasurableSpace (Fld hWin) := nearFld R
  refine (N25_2.measurable_fld_iff (α := Fld hWin)).2 fun φ => ?_
  have hsub : tsupport φ ⊆ (hWin : Set ℂ) := φ.tsupport_subset.trans ho
  set ψ : Test hWin := ⟨φ, φ.contDiff, φ.hasCompactSupport, hsub⟩ with hψ
  have has : asTest hWin φ = ψ := by
    have h : ∀ z, asTest hWin φ z = φ z :=
      Classical.epsilon_spec (p := fun χ : Test hWin => ∀ z, χ z = φ z) ⟨ψ, fun _ => rfl⟩
    exact TestFunction.ext fun z => h z
  have hvan : ∀ z, z ∉ R → ψ z = 0 := by
    intro z hz
    show φ z = 0
    exact image_eq_zero_of_notMem_tsupport fun h => hz (hs (φ.tsupport_subset h))
  have e : (fun T : Fld hWin => restrictField Ob T φ) = fun T => T ψ :=
    funext fun T => by rw [N2_3R.restrictField_apply ho, has]
  rw [e, measurable_iff_comap_le]
  exact le_iSup₂_of_le (f := fun (χ : Test hWin) (_ : ∀ x, x ∉ R → χ x = 0) =>
    MeasurableSpace.comap (fun T : Fld hWin => T χ) inferInstance) ψ hvan le_rfl

end IGBlueprint.Lib.N27_1
