import IGBlueprint.Lib.N21_1DiskRestartRandomTest
import IGBlueprint.Lib.N21_1DiskJointKernel

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair
open LQGMetric

/-- The actual rechart has a measurable version read from countably
many causal pushed tests and the common stopped mean. -/
theorem exists_diskRestart_rechartVersion {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Radial} {T : Ω → ℝ≥0} {a : CircleWord} {q b C : ℝ}
    {A : Ω → DiskField} (hAm : Measurable A) {U : Ω → CircleWord} (hUm : Measurable U)
    {ψ : ℕ → Ω → DiskTest} (hψ : ∀ n z,Measurable (fun ω => ψ n ω z))
    (hRead : ∀ᵐ ω ∂P,∀ n,∀ h : DiskField,(X ω).rechart (a.strength q) (chi q) b (T ω) h (diskGen n)=
      h (ψ n ω)+(regular dWin ((U ω).harmonic q C)) (diskGen n)-A ω (ψ n ω)) :
    ∃ F : Ω×DiskField → DiskField,Measurable F ∧
      ∀ᵐ ω ∂P,∀ h : DiskField,F (ω,h)=(X ω).rechart (a.strength q) (chi q) b (T ω) h := by
  let V (p : Ω×DiskField) (n : ℕ) := p.2 (ψ n p.1)+(regular dWin ((U p.1).harmonic q C)) (diskGen n)-A p.1 (ψ n p.1)
  have hV : Measurable V := by
    apply Measurable.of_eval
    intro n
    exact (((measurable_diskRandomPairing (H := Prod.snd) measurable_snd (fun z => (hψ n z).comp measurable_fst)).add
      ((measurable_distOn_apply _).comp ((measurable_diskInitialMean q C).comp (hUm.comp measurable_fst)))).sub
      (measurable_diskRandomPairing (H := A ∘ Prod.fst) (hAm.comp measurable_fst) (fun z => (hψ n z).comp measurable_fst)))
  let F (p : Ω×DiskField) := pairJInv dWin (diskGenLift (V p))
  refine ⟨F,(measurable_pairJInv dWin).comp (measurable_diskGenLift.comp hV),?_⟩
  filter_upwards [hRead] with ω hω h
  have he : V (ω,h)=diskGenValues ((X ω).rechart (a.strength q) (chi q) b (T ω) h) := funext fun n => (hω n h).symm
  change pairJInv dWin (diskGenLift (V (ω,h)))=_
  rw [he,diskGenLift_eval,pairJInv_pairJ]

end IGBlueprint.Lib.N21_1Pair
