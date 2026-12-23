import IGBlueprint.Lib.N45_1FinCover
import IGBlueprint.Lib.N74_1Norm

/-! # Node 45.1: normalization at the origin

A chart which is continuous up to the circle is normalized at the origin by a disk automorphism and stays continuous up to the circle. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N45_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N34_5Fin
open IGBlueprint.Lib.N74_1Full (pt_value continuousAt_value' closure_D)
open IGBlueprint.Lib.N74_1Norm

theorem exists_norm {U : Window} {f : SphereMap} (hf : Extended f disc (onSphere U)) (h0 : (0 : ℂ) ∈ points U) :
    ∃ s F, Chart U s F := by
  have hval : ∀ z ∈ D, f (pt z) = pt (localCoord f z) := fun z hz => by
    obtain ⟨w, -, hw⟩ := hf.1.2.2.1.mapsTo (mem_image_of_mem pt hz)
    show _ = pt (value (f (pt z))); rw [← hw]; rfl
  have hne : ∀ z ∈ D, f (pt z) ≠ pole := fun z hz => by rw [hval z hz]; exact OnePoint.coe_ne_infty _
  have hgd : DifferentiableOn ℂ (localCoord f) D := fun z hz =>
    (hf.1.2.2.2.2 z (mem_image_of_mem pt hz) (hne z hz)).differentiableWithinAt
  have hgi : InjOn (localCoord f) D := fun z hz w hw h => OnePoint.coe_injective
    (hf.1.2.2.1.injOn (mem_image_of_mem pt hz) (mem_image_of_mem pt hw) ((hval z hz).trans ((congrArg pt h).trans (hval w hw).symm)))
  obtain ⟨_, ⟨a, ha, rfl⟩, hfa⟩ := hf.1.2.2.1.surjOn (mem_image_of_mem pt h0)
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
  set c := deriv (localCoord f) a with hcdef
  have hc : c ≠ 0 := QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn isOpen_ball hgd hgi ha
  set l : ℂ := (‖c‖ : ℂ) / c with hldef
  have hl : ‖l‖ = 1 := by rw [hldef, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hc)]
  set M := mob a l with hM
  have hM0 : M 0 = a := mob_zero
  let F : SphereMap := fun x => f (pt (M (value x)))
  have hF : ∀ z : ℂ, F (pt z) = f (pt (M z)) := fun z => rfl
  have hpos : 0 < ‖c‖ * (1 - ‖a‖ ^ 2) := mul_pos (norm_pos_iff.2 hc) (by nlinarith [norm_nonneg a])
  have hexp : Real.exp (-(-Real.log (‖c‖ * (1 - ‖a‖ ^ 2)))) = ‖c‖ * (1 - ‖a‖ ^ 2) := by rw [neg_neg, Real.exp_log hpos]
  have hcl : ContinuousOn F (closure disc) := by
    rw [IGBlueprint.Lib.N76.closure_disc]
    have hv : ContinuousOn value (pt '' closedBall (0 : ℂ) 1) := by
      rintro _ ⟨z, -, rfl⟩; exact (continuousAt_value' z).continuousWithinAt
    have hvm : MapsTo value (pt '' closedBall (0 : ℂ) 1) (closedBall 0 1) := by
      rintro _ ⟨z, hz, rfl⟩; exact hz
    have h1 : ContinuousOn (fun x => pt (M (value x))) (pt '' closedBall (0 : ℂ) 1) :=
      OnePoint.continuous_coe.comp_continuousOn ((continuousOn_mob ha1 hl).comp hv hvm)
    refine hf.2.comp h1 ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [IGBlueprint.Lib.N76.closure_disc]
    exact ⟨M z, mem_closedBall_zero_iff.2 (mob_mem_closedBall ha1 hl (mem_closedBall_zero_iff.1 hz)), rfl⟩
  have hMd : ∀ z ∈ D, DifferentiableAt ℂ M z := fun z hz => differentiableAt_mob ha1 hl (mem_ball_zero_iff.1 hz).le
  have hMD : ∀ z ∈ D, M z ∈ D := fun z hz => mob_mem_ball ha1 hl hz
  refine ⟨-Real.log (‖c‖ * (1 - ‖a‖ ^ 2)), F, ⟨⟨hf.1.1, hf.1.2.1, ⟨?_, ?_, ?_⟩, hcl.mono subset_closure, ?_⟩, ?_, ?_⟩, hcl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hf.1.2.2.1.mapsTo (mem_image_of_mem pt (hMD z hz))
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    have := OnePoint.coe_injective (hf.1.2.2.1.injOn (mem_image_of_mem pt (hMD z hz)) (mem_image_of_mem pt (hMD w hw)) h)
    rw [injOn_mob ha1 hl (ball_subset_closedBall hz) (ball_subset_closedBall hw) this]
  · intro y hy
    obtain ⟨_, ⟨u, hu, rfl⟩, hyu⟩ := hf.1.2.2.1.surjOn hy
    obtain ⟨z, hz, hzu⟩ := surjOn_mob ha1 hl hu
    exact ⟨pt z, mem_image_of_mem pt hz, by rw [hF, show M z = u from hzu, hyu]⟩
  · intro z hz _
    obtain ⟨z', hz', he⟩ := hz
    rw [← OnePoint.coe_injective he]
    exact ((hgd.differentiableAt (isOpen_ball.mem_nhds (hMD z' hz'))).comp z' (hMd z' hz'))
  · rw [hF, hM0, hfa]
  · have h1 : HasDerivAt (localCoord f) c (M 0) := by
      rw [hM0]; exact (hgd.differentiableAt (isOpen_ball.mem_nhds ha)).hasDerivAt
    have h2 : HasDerivAt M (l * (1 - ((‖a‖ ^ 2 : ℝ) : ℂ))) 0 := by
      rw [← deriv_mob]; exact (hMd 0 zero_D).hasDerivAt
    have h3 : localCoord F = localCoord f ∘ M := rfl
    rw [h3, (h1.comp 0 h2).deriv, hexp, hldef]
    push_cast
    field_simp

end IGBlueprint.Lib.N45_1Fin
