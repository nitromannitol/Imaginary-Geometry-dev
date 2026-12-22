import IGBlueprint.Lib.N25_6OldPhaseTransport
import IGBlueprint.Lib.N25_6ReceivingArg

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper

/-- Compare the two absolute geometric phases on one surviving slit
domain. Cancellation at a single protected old anchor gives exact
equality everywhere, rather than equality modulo a turn. -/
theorem later_cut_lift_eq {D : Set ℂ} (hD : IsPreconnected D) (hDo : IsOpen D)
    {F F' h : ℂ→ℂ} {α α' b : ℂ→ℝ}
    (hF : DifferentiableOn ℂ F H) (hF' : DifferentiableOn ℂ F' H)
    (hDsub : D⊆H) (hh : DifferentiableOn ℂ h D) (hhH : MapsTo h D H)
    (hComp : EqOn F (F'∘h) D)
    (hα : Lift H F α) (hα' : Lift H F' α') (hb : Lift D h b)
    {L : Filter ℂ} [NeBot L] (hLD : D∈L)
    {B₁ B₂ δ₁ δ₂ θ₁ θ₂ : ℂ→ℝ} {d : ℝ}
    (hfα : EqOn α (fun w=>B₁ w-2*δ₁ w+θ₁ w) D)
    (hfα' : EqOn (fun w=>α' (h w)+b w) (fun w=>B₂ w-2*δ₂ w+θ₂ w) D)
    (hB : Tendsto (fun w=>B₂ w-B₁ w) L (𝓝 d))
    (hδ : Tendsto (fun w=>δ₂ w-δ₁ w) L (𝓝 d))
    (hθ : Tendsto (fun w=>θ₂ w-θ₁ w) L (𝓝 d)) :
    EqOn α (fun w=>α' (h w)+b w) D := by
  have hl : Lift D F (fun w=>α' (h w)+b w) := by
    refine ⟨(hα'.1.comp hh.continuousOn hhH).add hb.1,?_⟩
    intro w hw
    have h₁ := (hF'.differentiableAt (isOpen_H.mem_nhds (hhH hw))).hasDerivAt
    have h₂ := (hh.differentiableAt (hDo.mem_nhds hw)).hasDerivAt
    have hEq := eventuallyEq_of_mem (hDo.mem_nhds hw) hComp
    rw [hEq.deriv_eq,(h₁.comp w h₂).deriv]
    exact N4_5X.argOf_mul (hα'.2 _ (hhH hw)) (hb.2 w hw)
  have hlim := anchor_phase_cancel hB hδ hθ
  have hlim' : Tendsto (fun w=>(α' (h w)+b w)-α w) L (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [hLD] with w hw
    have h' : α' (h w)+b w=B₂ w-2*δ₂ w+θ₂ w := hfα' hw
    rw [h',hfα hw]
  have he := phase_eq_of_boundary_cancel hD hLD hl.1 (hα.1.mono hDsub)
    (fun w hw=>⟨hl.2 w hw,hα.2 w (hDsub hw)⟩) hlim'
  exact he.symm

/-- At a receiving infinity where the hydrodynamic transition adds
zero derivative phase, the identical normalized lift has the same
terminal angle. Only actual upper-side phase limits are required. -/
theorem later_cut_terminal_angle {α α' b : ℂ→ℝ} {h : ℂ→ℂ}
    {D : Set ℂ} (hEq : EqOn α (fun w=>α' (h w)+b w) D)
    {L : Filter ℂ} [NeBot L] (hLD : D∈L) {a a' : ℝ}
    (hA : Tendsto α L (𝓝 a)) (hA' : Tendsto (α'∘h) L (𝓝 a'))
    (hb : Tendsto b L (𝓝 0)) :
    a=a' := by
  have h := hA'.add hb
  simp only [add_zero] at h
  refine tendsto_nhds_unique hA (h.congr' ?_)
  filter_upwards [hLD] with w hw
  exact (hEq hw).symm

end IGBlueprint.Lib.N25_6
