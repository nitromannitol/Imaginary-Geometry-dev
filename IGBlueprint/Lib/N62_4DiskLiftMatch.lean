import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N62_4NormalizedLog
import IGBlueprint.Lib.N62_4TransitionLift
import IGBlueprint.Lib.N62_4FieldTransition

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N62_4
open QuantumZipper (H Hbar)
open N4_5X

/-- A normalized symmetric disk chart and its composed second chart
have precisely the continued transition argument, when grounded at one
live real point in the first chart. -/
theorem disk_lift_match {U : Set ℂ} (ho : IsOpen U) {G L₁ L₂ θ₁ θ₂ : ℂ→ℂ} {μ : ℂ→ℝ}
    (hGd : DifferentiableOn ℂ G U) (hμ : Lift (U∩H) G μ)
    (hL₁ : DifferentiableOn ℂ L₁ (ball 0 1)) (hL₂ : DifferentiableOn ℂ L₂ (ball 0 1))
    (hθ₁ : DifferentiableOn ℂ θ₁ (ball 0 1)) (hθ₂ : DifferentiableOn ℂ θ₂ (ball 0 1))
    (hExp₁ : ∀ z∈ball (0:ℂ) 1,exp (θ₁ z)=deriv L₁ z)
    (hExp₂ : ∀ z∈ball (0:ℂ) 1,exp (θ₂ z)=deriv L₂ z)
    (hSym₁ : ∀ z∈ball (0:ℂ) 1,θ₁ (conj z)=conj (θ₁ z))
    (hSym₂ : ∀ z∈ball (0:ℂ) 1,θ₂ (conj z)=conj (θ₂ z))
    (hComp : EqOn (G ∘ L₁) L₂ (ball 0 1))
    (hLm : MapsTo L₁ (halfDisk 1) (U∩H))
    {q : ℝ} (hq : (q:ℂ)∈ball 0 1) {p : ℂ} (hp : L₁ q=p)
    (hμlim : Tendsto μ (𝓝[U∩H] p) (𝓝 0)) :
    EqOn (fun z=>(θ₂ z).im-(θ₁ z).im) (μ ∘ L₁) (halfDisk 1) := by
  have hB : halfDisk 1⊆ball (0:ℂ) 1 := inter_subset_right
  have hLift₁ : Lift (halfDisk 1) L₁ (fun z=>(θ₁ z).im) :=
    ⟨continuous_im.comp_continuousOn (hθ₁.continuousOn.mono hB),
      fun z hz=>hExp₁ z (hB hz) ▸ argOf_exp (θ₁ z)⟩
  have hLift₂ : Lift (halfDisk 1) L₂ (fun z=>(θ₂ z).im) :=
    ⟨continuous_im.comp_continuousOn (hθ₂.continuousOn.mono hB),
      fun z hz=>hExp₂ z (hB hz) ▸ argOf_exp (θ₂ z)⟩
  have hqcl : (q:ℂ)∈closure (halfDisk 1) :=
    N6_3Nest.cdisk_sub_closure one_pos ⟨by simp,(mem_ball_zero_iff.mp hq).le⟩
  have hzero₁ : (θ₁ q).im=0 := by
    have h := hSym₁ q hq
    rw [conj_ofReal] at h
    exact conj_eq_iff_im.mp h.symm
  have hzero₂ : (θ₂ q).im=0 := by
    have h := hSym₂ q hq
    rw [conj_ofReal] at h
    exact conj_eq_iff_im.mp h.symm
  have hl₁ : Tendsto (fun z=>(θ₁ z).im) (𝓝[halfDisk 1] (q:ℂ)) (𝓝 0) := by
    rw [←hzero₁]
    exact (continuous_im.continuousAt.comp (hθ₁.continuousOn.continuousAt (isOpen_ball.mem_nhds hq))).tendsto.mono_left nhdsWithin_le_nhds
  have hl₂ : Tendsto (fun z=>(θ₂ z).im) (𝓝[halfDisk 1] (q:ℂ)) (𝓝 0) := by
    rw [←hzero₂]
    exact (continuous_im.continuousAt.comp (hθ₂.continuousOn.continuousAt (isOpen_ball.mem_nhds hq))).tendsto.mono_left nhdsWithin_le_nhds
  have hLlim : Tendsto L₁ (𝓝[halfDisk 1] (q:ℂ)) (𝓝[U∩H] p) := by
    rw [←hp]
    exact tendsto_nhdsWithin_iff.2
      ⟨(hL₁.continuousOn.continuousAt (isOpen_ball.mem_nhds hq)).tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall hLm⟩
  exact normalized_transition_lift (N26_2.isOpen_halfDisk 1)
    ((convex_halfSpace_im_gt 0).inter (convex_ball (0:ℂ) 1)).isPreconnected
    (ho.inter QuantumZipper.isOpen_H) (hL₁.mono hB) (hGd.mono inter_subset_left)
    hLm (hComp.mono hB) hLift₁ hLift₂ hμ hqcl hl₁ hl₂ (hμlim.comp hLlim)

end IGBlueprint.Lib.N62_4
