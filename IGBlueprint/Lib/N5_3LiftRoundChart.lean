import IGBlueprint.Lib.N5_3LiftRoundBase

/-! Existence of the round-disk inclusion lift with the explicit Cayley coordinate correction. -/

set_option autoImplicit false

noncomputable section

open Set Topology Complex Metric

namespace IGBlueprint.Lib.N5_3LiftRoundChart

open IGBlueprint IGBlueprint.Lib.N4_2 IGBlueprint.Lib.N5_3LiftCayley IGBlueprint.Lib.N5_3LiftRoundBase
open QuantumZipper.CA (cayley cayleyInv)

/-- A half-plane chart with a continuous divided-difference argument has a continuous
round-disk divided-difference argument with the correct source and target corrections. -/
theorem exists_round_dd_lift {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f H)
    (hfm : MapsTo f H H) (hfi : InjOn f H) {b : ℂ × ℂ → ℝ}
    (hb : ContinuousOn b (H ×ˢ H)) (hb' : ∀ p ∈ H ×ˢ H, ArgOf (b p) (dd f p.1 p.2)) :
    ∃ B : ℂ × ℂ → ℝ, ContinuousOn B (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) ∧
      (∀ p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1,
        ArgOf (B p) (dd (cayley ∘ f ∘ cayleyInv) p.1 p.2)) ∧
      ∀ p ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1,
        B p = cayleyCorrection (f (cayleyInv p.1)) (f (cayleyInv p.2)) +
          b (cayleyInv p.1,cayleyInv p.2) - cayleyCorrection (cayleyInv p.1) (cayleyInv p.2) := by
  let U := ball (0 : ℂ) 1
  have hne (z : ℂ) (hz : z ∈ U) : z ≠ 1 := by
    intro h
    subst z
    simpa [U] using hz
  have hi : MapsTo cayleyInv U H := fun z hz => QuantumZipper.CA.cayleyInv_mem_H hz
  have hc : ContinuousOn cayleyInv U := QuantumZipper.CA.continuousOn_cayleyInv.mono hne
  have hfci : ContinuousOn (f ∘ cayleyInv) U := hf.continuousOn.comp hc hi
  let C := fun p : ℂ × ℂ => cayleyCorrection p.1 p.2
  have hC : ContinuousOn C (H ×ˢ H) :=
    continuous_cayley_dd_argument.mono fun p hp =>
      ⟨(show 0 < p.1.im from hp.1).le,(show 0 < p.2.im from hp.2).le⟩
  let Z := fun p : ℂ × ℂ => (cayleyInv p.1,cayleyInv p.2)
  let W := fun p : ℂ × ℂ => (f (cayleyInv p.1),f (cayleyInv p.2))
  have hZ : ContinuousOn Z (U ×ˢ U) :=
    (hc.comp continuous_fst.continuousOn fun _ hp => hp.1).prodMk
      (hc.comp continuous_snd.continuousOn fun _ hp => hp.2)
  have hW : ContinuousOn W (U ×ˢ U) :=
    (hfci.comp continuous_fst.continuousOn fun _ hp => hp.1).prodMk
      (hfci.comp continuous_snd.continuousOn fun _ hp => hp.2)
  have hZm : MapsTo Z (U ×ˢ U) (H ×ˢ H) := fun p hp => ⟨hi hp.1,hi hp.2⟩
  have hWm : MapsTo W (U ×ˢ U) (H ×ˢ H) := fun p hp => ⟨hfm (hi hp.1),hfm (hi hp.2)⟩
  let B := fun p => C (W p) + b (Z p) - C (Z p)
  have hB : ContinuousOn B (U ×ˢ U) :=
    ((hC.comp hW hWm).add (hb.comp hZ hZm)).sub (hC.comp hZ hZm)
  refine ⟨B,hB,?_,fun p hp => rfl⟩
  intro p hp
  have hfd := hf.differentiableAt ((isOpen_lt continuous_const continuous_im).mem_nhds (hi hp.2))
  have h := conjugate_cayley_dd_argument (hi hp.1) (hi hp.2) hfd hfm hfi (hb' (Z p) (hZm hp))
  simpa only [B,C,W,Z,cayleyCorrection,QuantumZipper.CA.cayley_cayleyInv (hne p.1 hp.1),
    QuantumZipper.CA.cayley_cayleyInv (hne p.2 hp.2)] using h

end IGBlueprint.Lib.N5_3LiftRoundChart
