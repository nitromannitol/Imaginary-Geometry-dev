import IGBlueprint.Lib.N25_6PathDividedLift
import IGBlueprint.Lib.N25_6AbsoluteChartLift

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N5_3LiftDivide

/-- The chart-independent sampled terminal read gives the precise
finite derivative argument of every genuinely normalized finite
chart. Only the reciprocal chart requires a holomorphic continuation
near the launch; the physical chart needs reflection at reception. -/
theorem terminal_read_of_finite_chart {γ V η : ℝ→ℂ} {g P : ℂ→ℂ}
    {U O : Set ℂ} (hU : IsOpen U) (hO : IsOpen O)
    (hg : DifferentiableOn ℂ g U) (hP : DifferentiableOn ℂ P O)
    (hγ : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (hγU : MapsTo γ (Icc 0 1) U) (hγ₀ : γ 0=0) (hγ₁ : γ 1=1)
    (hγH : ∀ t∈Ioo 0 1,0<(γ t).im)
    (hV : EqOn V (g∘γ) (Icc 0 1)) (hVi : InjOn V (Icc 0 1))
    (hη : ∀ t∈Icc 0 1,η t=P (γ t)) (hηH : ∀ t∈Ioo 0 1,0<(η t).im)
    {x : ℝ} (hη₁ : η 1=(x:ℂ)) (h1O : (1:ℂ)∈O)
    (hP' : 0<(deriv P 1).re) (hP'real : (deriv P 1).im=0)
    {W C : ℝ} (hp : ‖V 0‖=1) (hVm : ∀ t∈Ioc 0 1,‖V t‖<1)
    {δ θ : ℝ→ℝ} (hδ : ContinuousOn δ (Icc 0 1))
    (hδa : ∀ t∈Icc 0 1,ArgOf (δ t) (V t)) (hδ₀ : δ 0=W)
    (hθ : ContinuousOn θ (Icc 0 1))
    (hθa : ∀ t∈Icc 0 1,ArgOf (θ t) (deriv g (γ t))) (hθ₀ : θ 0=W+π/2) :
    terminalAngleRead C W V η x=C-2*δ 1+θ 1 := by
  obtain ⟨d,hd,hda,hdiag⟩:=exists_path_dd_lift hU hg hγ hγi hγU hV hVi hθ hθa
  have hVc : ContinuousOn V (Icc 0 1) := (hg.continuousOn.comp hγ hγU).congr hV.symm
  have hW : ArgOf W (V 0) := by rw [←hδ₀];exact hδa 0 (by norm_num)
  have hd0 : d (0,0)=W+π/2 := (hdiag 0 (by norm_num)).trans hθ₀
  obtain ⟨hB,hBa,hB0⟩:=receiving_secant_branch hγ hγi hγ₀ hγ₁ hγH hV hVc hp hW hVm hd hd0 hda
  let B (t:ℝ):=d (1,t)+Complex.arg (1-γ t)
  have hLim := receiving_secant_limit hγ hγ₁ hγH hηH hO hP h1O hη hη₁ hP' hP'real hd
    (B:=B) (fun _ _=>rfl)
  rw [hdiag 1 (by norm_num)] at hLim
  exact terminalAngleRead_eq hδ hδa hδ₀ hB hBa hB0 hLim

end IGBlueprint.Lib.N25_6
