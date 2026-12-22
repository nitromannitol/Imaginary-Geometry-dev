import IGBlueprint.Lib.N27_1RefScale
import IGBlueprint.Lib.N27_1RefNear
import IGBlueprint.Lib.N4_6TestCode
import IGBlueprint.Lib.N25_2FieldMeas
import InteractingSLE.GFF.PushforwardMeas
import IGBlueprint.Lib.N27_1_RestrictNear

/-! 27.1: a measurable family of tests inside the observed window is read measurably. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open RefLaw RefScale RefNear
open InteractingSLE.Chart (pullField pushTest)

theorem PullOnObs {Ob : Window} {R : Set ℂ} (ho : Ob ≤ hWin) (hs : points Ob ⊆ R)
    {Rc : Type} [mR : MeasurableSpace Rc] {F : Rc → Test hWin}
    (hf : ∀ z, Measurable fun r => F r z) {A : Set Rc} (ha : MeasurableSet A)
    (ht : ∀ r ∈ A, tsupport (F r) ⊆ Ob) :
    Measurable[mR.prod (nearFld R)] (fun p : Rc × Fld hWin =>
      if p.1 ∈ A then p.2 (F p.1) else (0 : ℝ)) := by
  obtain ⟨E, hE, hEv⟩ := N4_6TestCode.exists_test_pairing_version (Ω := Rc) (U := Ob)
    (F := fun r z => F r z) hf
  have hg : Measurable[mR.prod (nearFld R)]
      (fun p : Rc × Fld hWin => (p.1, restrictField Ob p.2)) := by
    letI : MeasurableSpace (Fld hWin) := nearFld R
    exact measurable_fst.prodMk ((RestrictNear ho hs).comp measurable_snd)
  have e : (fun p : Rc × Fld hWin => if p.1 ∈ A then p.2 (F p.1) else (0 : ℝ))
      = fun p => if p.1 ∈ A then E (p.1, restrictField Ob p.2) else 0 := by
    funext p
    by_cases h : p.1 ∈ A
    · rw [if_pos h, if_pos h]
      set φ : Test Ob := RefNear.toObs (F p.1) (ht p.1 h) with hφ
      have has : asTest hWin φ = F p.1 := by
        have h' : ∀ z, asTest hWin φ z = φ z :=
          Classical.epsilon_spec (p := fun χ : Test hWin => ∀ z, χ z = φ z) ⟨F p.1, fun _ => rfl⟩
        exact TestFunction.ext fun z => h' z
      rw [hEv p.1 (restrictField Ob p.2) φ (fun _ => rfl), N2_3R.restrictField_apply ho, has]
    · rw [if_neg h, if_neg h]
  rw [e]
  letI : MeasurableSpace (Fld hWin) := nearFld R
  exact Measurable.ite (measurable_fst ha) (hE.comp hg) measurable_const

end IGBlueprint.Lib.N27_1
