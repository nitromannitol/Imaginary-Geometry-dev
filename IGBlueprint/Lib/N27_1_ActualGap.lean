import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_2Lift
import IGBlueprint.Lib.N27_3_RealWindow
import IGBlueprint.Lib.N27_1_AllArcs
import IGBlueprint.Lib.N27_1_FamilyExit
import IGBlueprint.Lib.N27_1_SampleGap

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem ActualGap {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background}
    {k θ : ℝ} {z : ℕ → ℂ} {h : Ω → Fld b.U} {γ : Ω → ℕ → Ray}
    (hf : OrdinaryFamily b k P z (fun _ => θ) h γ)
    {T : Ω → ℝ} (e : Side) :
    ∀ᵐ x ∂P, ∀ i : ℕ, ∀ (g : ℂ → ℂ) (L : ℂ → ℂ → ℝ),
      let a := Passage.ray b.U (z 0) (γ x 0) k θ
      let q := Passage.ray b.U (z i) (γ x i) k θ
      ContinuousOn g (closure trialDisk) → InjOn g (closure trialDisk) →
      MapsTo g (closure trialDisk) (points b.U) → Disjoint (g '' trialDisk) (a.earlier (T x)) →
      readyBank a (T x) e g L → markedSuccess q k e g L →
      capContact a q k e (T x) (g '' trialDisk) := by
  filter_upwards [AllArcs hf, FamilyExit hf] with x hr he i g L
  intro a q hc hi hu hd hb hs
  exact SampleGap (U := b.U) (z := z i) hf.1 (hr i) (he i) hc hi hu hd hb rfl hs

end IGBlueprint.Lib.N27_1
