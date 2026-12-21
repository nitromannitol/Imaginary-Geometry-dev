import IGBlueprint.Lib.N28_2ActualEarlyMark
import IGBlueprint.Lib.N28_2SeedAnnulusConstants

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N21_3 N24_3

/-- The actual W3 marked history has the prescribed relative
real tip logarithm at every sufficiently early live cut. The
constants are chosen once from the fixed analytic seed chart. -/
theorem early_mark_history {e y : PlaneRay} {T : ℝ} {σ : ℝ≃oℝ}
    (he : e.geometricTo T) (hy : y.geometricTo (σ T))
    (he0 : ∀ s≤T,e.η s≠0) (hy0 : ∀ s≤T,y.η (σ s)≠0)
    {c : InteriorChart} (hc : c.good) {W : ℂ≃ₜℂ} {O : Set ℂ} (hO : IsOpen O)
    (hOU : O⊆points c.U) (hKO : e.trace T⊆O) (hWF : EqOn W c.f O)
    {A C : ℝ→ℂ→ℂ} (hAC : PhysicalChartHistory e y T σ W c O A C)
    (hMark : ∀ s≤T,(y.U (σ s),y.X (σ s))=imageMark (fun u=>u+closedArgument
      (relativeArgument e y s (σ s) W (totalChartArgument c) (A s)) (cis u)) (e.U s) (e.X s))
    {D₀ K : ℂ→ℂ} (hD : DifferentiableOn ℂ D₀ (points c.U))
    (hK : DifferentiableOn ℂ K (points c.U)) (hDK : D₀ 0=K 0)
    (hExp : ∀ z∈points c.U,Complex.exp (D₀ z)=deriv c.f z ∧
      Complex.exp (K z)=N4_2.dd c.f z 0)
    (hDa : ∀ z∈points c.U,(D₀ z).im= -totalChartArgument c (c.f z)) :
    ∀ᶠ s in atBot,(y.tipLog (σ s)).im-(e.tipLog s).im=(K (e.η s)).im := by
  have hO0 : (0:ℂ)∈O := hKO (zero_mem_trace e T)
  obtain ⟨hf,hg⟩ := chart_bijections hc
  obtain ⟨δ,hδ,C₀,hC₀,hBall,hSmallDK,hDist⟩ := seed_annulus_constants hO hOU c.U.isOpen hO0
    hf.1.continuousOn hf.2.injOn hc.2.2.1 hD.continuousOn hK.continuousOn hDK
  obtain ⟨η,hη,hη1,hLog⟩ := N21_2.extLogs_uniform_small (Real.pi/8) (by positivity)
  have hExpS := Real.tendsto_exp_atBot
  have hExpT := Real.tendsto_exp_atBot.comp σ.tendsto_atBot
  have hS : ∀ᶠ s : ℝ in atBot,5*Real.exp s<δ/2 ∧ Real.exp s/δ<η := by
    filter_upwards [hExpS.eventually (gt_mem_nhds (show 0<δ/10 by positivity)),
      hExpS.eventually (gt_mem_nhds (show 0<δ*η by positivity))] with s hs hs'
    exact ⟨by linarith,(div_lt_iff₀ hδ).2 (by simpa [mul_comm] using hs')⟩
  have hT : ∀ᶠ s : ℝ in atBot,5*Real.exp (σ s)≤C₀/2 ∧ 2*Real.exp (σ s)/C₀<η := by
    filter_upwards [hExpT.eventually (gt_mem_nhds (show 0<C₀/10 by positivity)),
      hExpT.eventually (gt_mem_nhds (show 0<C₀*η/2 by positivity))] with s hs hs'
    exact ⟨by linarith,(div_lt_iff₀ hC₀).2 (by nlinarith)⟩
  have hOV : W '' O⊆points c.V := by
    rintro z ⟨w,hw,rfl⟩
    rw [hWF hw]
    exact hf.2.mapsTo (hOU hw)
  have ha : ContinuousOn (totalChartArgument c) (W '' O) :=
    (hc.2.2.2.2.2.2.1.mono hOV).congr (fun z hz=>totalChartArgument_eq c (hOV hz))
  filter_upwards [eventually_le_atBot T,hS,hT] with s hs hS' hT'
  obtain ⟨ρ,hρ,hρ1,hRef,hRefi,hRefN,hClear⟩ := hAC.collar s hs
  have heTip := ((he.2.2.2 s hs).2.1)
  have hyTip := ((hy.2.2.2 (σ s) (σ.monotone hs)).2.1)
  have hTip : e.η s∈points c.U := hOU (hKO (mem_insert_of_mem 0 ⟨s,hs,rfl⟩))
  exact actual_early_mark heTip hyTip (he0 s hs) (hy0 s hs) c.U.isOpen hO hOU hf.1 hf.2.injOn
    hc.2.2.1 hD hK hExp W hWF ha (fun x hx=>chart_argument_inverse_deriv hc (hOU hx))
    (fun x hx=>hDa x (hOU hx)) (hAC.contA s hs) (hAC.bijA s hs).mapsTo (hAC.chart s hs)
    (hAC.unit s hs) hρ hρ1 hRef hRefi hRefN hClear (hMark s hs) hδ hC₀ hη hη1 hBall hTip
    hS'.1 hT'.1 hS'.2 hT'.2 hLog hSmallDK hDist

end IGBlueprint.Lib.N28_2
