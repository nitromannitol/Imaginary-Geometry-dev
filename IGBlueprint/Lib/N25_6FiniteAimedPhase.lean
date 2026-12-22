import IGBlueprint.Lib.N25_6FiniteAimedReceiver
import IGBlueprint.Lib.N25_6AimedNormalize
import IGBlueprint.Lib.N25_6FiniteChartLift

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper

/-- The finite receiver coordinate retains the exact calibrated disk
and derivative arguments of any admissible pole chart. -/
theorem finite_aimed_phase {e : PlaneRay} {s : ℝ} {z : ℂ}
    {F g : ℂ→ℂ} {α δ θ : ℂ→ℝ}
    (hgd : DifferentiableOn ℂ g H)
    (hδ : ContinuousOn δ H) (hδa : ∀ w∈H,ArgOf (δ w) (g w))
    (hθ : Lift H g θ)
    (hδ₀ : Tendsto δ (𝓝[H] (0:ℂ)) (𝓝 (-e.U s)))
    (hθ₀ : Tendsto θ (𝓝[H] (0:ℂ)) (𝓝 (-e.U s+Real.pi/2)))
    (hForm : EqOn α (fun w=>exteriorPhase e s (F w-z)-2*δ w+θ w) H) :
    let f:=F∘poleReceive
    let j:=g∘poleReceive
    let β:=fun v=>α (poleReceive v)+poleReceiveLift v
    let d:=δ∘poleReceive
    let b:=fun v=>θ (poleReceive v)+poleReceiveLift v
    ContinuousOn d H∧(∀ w∈H,ArgOf (d w) (j w))∧Lift H j b∧
      Tendsto d (𝓝[H] (0:ℂ)) (𝓝 (-e.U s))∧
      Tendsto b (𝓝[H] (0:ℂ)) (𝓝 (-e.U s+Real.pi/2))∧
      EqOn β (fun w=>exteriorPhase e s (f w-z)-2*d w+b w) H := by
  intro f j β d b
  obtain ⟨hpH,_,hpd,hpLift⟩ := poleReceive_spec
  have hp0 : Tendsto poleReceive (𝓝[H] (0:ℂ)) (𝓝[H] (0:ℂ)) := by
    have hpC : ContinuousAt poleReceive (0:ℂ) :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_,(eventually_mem_nhdsWithin (s:=H) (a:=(0:ℂ))).mono hpH⟩
    simpa [poleReceive] using hpC.tendsto.mono_left nhdsWithin_le_nhds
  have hpl0 : Tendsto poleReceiveLift (𝓝[H] (0:ℂ)) (𝓝 0) := by
    have harg : ContinuousAt Complex.arg (1:ℂ) :=
      Complex.continuousAt_arg (mem_slitPlane_iff.2 (Or.inl (by simp)))
    have hs : ContinuousAt (fun u:ℂ=>1-u) 0 := continuousAt_const.sub continuousAt_id
    have harg' : ContinuousAt Complex.arg ((fun u:ℂ=>1-u) 0) := by
      show ContinuousAt Complex.arg (1-0)
      rw [sub_zero]
      exact harg
    have h := (harg'.comp hs).const_mul (-2)
    change Tendsto (fun v:ℂ=>-2*Complex.arg (1-v)) (𝓝[H] (0:ℂ)) (𝓝 0)
    simpa [Function.comp_def,Complex.arg_one] using h.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨hδ.comp hpd.continuousOn hpH,fun w hw=>hδa _ (hpH hw),
    ⟨(hθ.1.comp hpd.continuousOn hpH).add hpLift.1,?_⟩,hδ₀.comp hp0,?_,?_⟩
  · intro v hv
    have hg' := (hgd.differentiableAt (isOpen_H.mem_nhds (hpH hv))).hasDerivAt
    have hp' := (hpd.differentiableAt (isOpen_H.mem_nhds hv)).hasDerivAt
    change ArgOf (θ (poleReceive v)+poleReceiveLift v) (deriv (g∘poleReceive) v)
    rw [(hg'.comp v hp').deriv]
    exact N4_5X.argOf_mul (hθ.2 _ (hpH hv)) (hpLift.2 _ hv)
  · simpa using (hθ₀.comp hp0).add hpl0
  · intro v hv
    dsimp [β,f,d,b]
    rw [hForm (hpH hv)]
    ring

end IGBlueprint.Lib.N25_6
