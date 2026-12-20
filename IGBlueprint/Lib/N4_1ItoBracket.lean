import IGBlueprint.Lib.N4_1ItoSquare
import IGBlueprint.Lib.N4_1ItoSquareTests
import IGBlueprint.Lib.N4_1ItoMoving

/-! The compensated square of the moving chart is a martingale.
The compensating clock integrates the square of the sampled spatial
derivative against the original bracket density. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {M Q G D H I : ℝ≥0 → Ω → ℝ} {K C : ℝ}

theorem moving_bracket {α : ℝ → Ω → ℝ} (hk : 0 ≤ K) (hc : 0 ≤ C)
    (hm : Martingale M 𝓕 P) (hb : ∀ t ω, |M t ω| ≤ K)
    (hm' : ∀ ω, Continuous (M · ω))
    (he : Q = fun t ω => M t ω ^ 2 - ∫ u in (0 : ℝ)..t, α u ω)
    (hq : Martingale Q 𝓕 P) (hα0 : ∀ u ω, 0 ≤ α u ω) (hαK : ∀ u ω, α u ω ≤ K)
    (hαm : ∀ ω, Measurable (α · ω))
    (hd : StronglyAdapted 𝓕 D) (hh : StronglyAdapted 𝓕 H)
    (hg : StronglyAdapted 𝓕 G) (hi : StronglyAdapted 𝓕 I)
    (hdK : ∀ t ω, |D t ω| ≤ K) (hhK : ∀ t ω, |H t ω| ≤ K)
    (hgK : ∀ t ω, |G t ω| ≤ K) (hiK : ∀ t ω, |I t ω| ≤ K)
    (hp : ∀ᵐ ω ∂P, Nonempty (ChartPathData (M · ω) (Q · ω) (G · ω) (D · ω) (H · ω) K C))
    (hgc : ∀ᵐ ω ∂P, UniformContinuous (G · ω))
    (hdc : ∀ᵐ ω ∂P, UniformContinuous (fun t => D t ω ^ 2))
    (hi' : ∀ᵐ ω ∂P, SquareClock (D · ω)
      (fun t : ℝ≥0 => ∫ u in (0 : ℝ)..t, α u ω) (I · ω) K (α · ω)) :
    Martingale (fun t ω => G t ω ^ 2 - I t ω) 𝓕 P := by
  let B := 4*(2*C)*(K+K)^2 + (K+K)*((K+K)+(K+K)) + (K+K)
  let c := 4*(2*C)
  let F := 2*K*c+K+B
  have hB : 0 ≤ B := by unfold B;positivity
  have hC : 0 ≤ c := by unfold c;positivity
  have hF : 0 ≤ F := by unfold F;positivity
  obtain ⟨h₁,h₂,h₃⟩ := square_adapted hm.stronglyAdapted hd hg hh hi
  obtain ⟨b₁,b₂,b₃⟩ := square_bounds hk hb hdK hgK hhK hiK
  refine martingale_of_controlled_trades (C := 2*K*c+F*(2*K+2*K*F))
    (B := squareCost K F (B+2*K+2*K^2))
    hm hb hm' he hq hα0 hαK hαm h₁ h₂ b₁ b₂ h₃ (by positivity) b₃
    (by unfold squareCost;positivity) ?_
  filter_upwards [hp,hgc,hdc,hi'] with ω hpω hgω hdω hiω
  obtain ⟨p⟩ := hpω
  have htr := p.trades (M := M) (Q := Q) (D := D) (G := G) (H := H) (ω := ω) hk hc
    (fun t => hb t ω) (fun t => hdK t ω) (fun t => hhK t ω)
  exact square_trades hk hC hB (fun t => hb t ω) (fun t => hgK t ω)
    (fun t => hdK t ω) (fun t => hhK t ω) p.Mcont hgω hdω
    (fun t => congrFun (congrFun he t) ω) hiω htr

end IGBlueprint.Lib.N4_1
