import IGBlueprint.S42FirstData
import IGBlueprint.BoundaryTips
import IGBlueprint.CounterBands
import IGBlueprint.S35Targets
import IGBlueprint.Lib.N42_2Fin
import IGBlueprint.Lib.N42_3Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 42.2. The fixed target e = ∞ in the initial inward chart and
the unmoved root x = 0 require only legality. In all cases x is
measured from the outward root in the chart with a at infinity. -/
theorem n42_2 (K : ℝ) (w : Word) (U : Region) (a y e : Sph) (f : SphereMap)
    (x : ℝ) (u : BoundaryPlan) (hK : 4 < K) (hw : w.legal)
    (hf : StripChart f U a y) (he : e ∈ frontier half) (hne : e ≠ pt 0)
    (hr : e ≠ pole ∨ x ≠ 0 → w.branching K) (hu : u.strict) :
    tipComparison K w e x u f := by
  exact Lib.N42_2.n42_2_of n35_3 K w U a y e f x u hK hw hf he hne hr hu

/-- 42.3. Only φ is required to be initially admissible. Other
schedules can stop at a threshold, including a threshold at zero. -/
theorem n42_3 (K : ℝ) (w : Word) (A : Set ℝ) (φ : ℝ) (D : ChordDictionary)
    (hK : 4 < K) (hw : w.legal) (ha : A.Countable) (hi : A ⊆ ordinaryAngles)
    (hc : ordinaryAngles ⊆ closure A) (hφ : φ ∈ A)
    (hr : ((w.outerSteps K).word (dual K) 0 φ).ready) (hv : D.valid A)
    (hd : ∀ᵐ h ∂(w.outerSteps K).law,
      D.dense (SwitchState.start (dual K) (w.outerSteps K) 0 h) (dual K) A) :
    (∀ᵐ h ∂(w.outerSteps K).law, firstExhaustion K w A φ D h) ∧
    extraStarts K w A φ D := by
  exact Lib.N42_3Fin.n42_3 K w A φ D hK hw ha hi hc hφ hr hv hd

end IGBlueprint
