import IGBlueprint.Lib.N4_1CanonicalReflection
import InteractingSLE.Spec.ZhanGT4.FrozenMeas

/-! At an adapted protected real point, every reflected map-out
derivative is measurable by the forward limit of the measurable
interior derivatives. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem measurable_reflected_mapOut {Ω : Type} [MeasurableSpace Ω] {G : Set Ω} (hG : MeasurableSet G)
    {E : Ω → Set ℂ} (hE : ∀ ω ∈ G, IsHPHull (E ω))
    (hdom : ∀ z : ℂ, MeasurableSet {ω | ω ∈ G ∧ z ∈ H \ E ω})
    (hder : ∀ (k : ℕ) (z : ℂ), Measurable ({ω | ω ∈ G ∧ z ∈ H \ E ω}.indicator fun ω => deriv^[k] (mapOut (E ω)) z))
    {q : Ω → ℝ} (hq : Measurable (G.indicator fun ω => (q ω : ℂ)))
    (hd : ∀ ω ∈ G, ∃ δ > 0, Disjoint (ball (q ω : ℂ) δ) (E ω)) (k : ℕ) :
    Measurable (G.indicator fun ω => deriv^[k] (reflectMapOut (mapOut (E ω))) (q ω : ℂ)) := by
  apply ZhanGT4.measurable_indicator_of_tendsto' hG (D := fun ω => H \ E ω)
    (f := fun ω => deriv^[k] (mapOut (E ω))) (q := fun ω => (q ω : ℂ))
    (fun ω hω => (hE ω hω).2.2.1) hdom (hder k) hq
  · intro ω hω
    obtain ⟨δ,hδ,hdisj⟩ := hd ω hω
    exact closure_mono (ball_half_inter_H_subset hdisj)
      (subset_closure_ball_inter_H (q ω : ℂ) (δ/2) ⟨mem_ball_self (by positivity),by simp [Hbar]⟩)
  · intro ω hω
    obtain ⟨δ,hδ,hdisj⟩ := hd ω hω
    let R := mapOut (E ω)
    let F := reflectMapOut R
    let B := ball (q ω : ℂ) (δ/2)
    have hR : IsMapOut (E ω) R := ConformalImage.isMapOut_mapOut (hE ω hω)
    have hF : DifferentiableOn ℂ F B := (reflectMapOut_protected (hE ω hω) hR hδ hdisj).1
    have hBc : (q ω : ℂ) ∈ B := mem_ball_self (by positivity)
    have hFc := (ZhanGT4.differentiableOn_iterate_deriv hF isOpen_ball k).continuousOn.continuousAt (isOpen_ball.mem_nhds hBc)
    have ht : Tendsto (deriv^[k] F) (𝓝[H \ E ω] (q ω : ℂ)) (𝓝 (deriv^[k] F (q ω : ℂ))) :=
      hFc.tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hBc),self_mem_nhdsWithin] with z hz hzD
    have hzB : z ∈ B ∩ H := ⟨hz,hzD.1⟩
    have he : F =ᶠ[𝓝 z] R := by
      filter_upwards [(isOpen_ball.inter QuantumZipper.isOpen_H).mem_nhds hzB] with w hw
      exact reflectMapOut_of_pos R hw.2
    exact ZhanGT4.eventuallyEq_iterate_deriv he k |>.eq_of_nhds

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.measurable_reflected_mapOut
