import IGBlueprint.Lib.N4_1ItoWindow
import IGBlueprint.Lib.N4_1ItoSpeed
import IGBlueprint.Lib.N4_1ItoBracket

/-! Assemble the two chart martingales for a Brownian driver stopped at
a possibly random time, using compact bounds valid on that window. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
open Semimart

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B G D H I : ℝ≥0 → Ω → ℝ} {K C : ℝ} {σ : Ω → ℝ≥0}

theorem stopped_chart_pair (hB : IsFilteredBrownianReal 𝓕 B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (hk : 1 ≤ K) (hc : 0 ≤ C) (hσK : ∀ ω, (σ ω : ℝ) ≤ K)
    (hb : ∀ t ω, |B (min t (σ ω)) ω| ≤ K)
    (hd : StronglyAdapted 𝓕 D) (hh : StronglyAdapted 𝓕 H)
    (hg : StronglyAdapted 𝓕 G) (hi : StronglyAdapted 𝓕 I)
    (hdK : ∀ t ω, |D t ω| ≤ K) (hhK : ∀ t ω, |H t ω| ≤ K)
    (hgK : ∀ t ω, |G t ω| ≤ K) (hiK : ∀ t ω, |I t ω| ≤ K)
    (hgc : ∀ ω, Continuous (G · ω)) (hdc : ∀ ω, Continuous (D · ω))
    (hgσ : ∀ t ω, G (min t (σ ω)) ω = G t ω)
    (hdσ : ∀ t ω, D (min t (σ ω)) ω = D t ω)
    (hiσ : ∀ t ω, I (min t (σ ω)) ω = I t ω)
    (hI : ∀ ω, ∀ t ≤ σ ω, I t ω = ∫ u in (0 : ℝ)..t, D u.toNNReal ω ^ 2)
    (hp : ∀ᵐ ω ∂P, Nonempty (ChartPathData (fun t => B (min t (σ ω)) ω)
       (fun t => B (min t (σ ω)) ω ^ 2 - ↑(min t (σ ω))) (G · ω) (D · ω) (H · ω) K C)) :
    Martingale G 𝓕 P ∧ Martingale (fun t ω => G t ω ^ 2 - I t ω) 𝓕 P := by
  haveI := hB.1.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let M := fun t ω => B (min t (σ ω)) ω
  let Q := fun t ω => M t ω ^ 2 - ↑(min t (σ ω))
  let α := fun u ω => cut (σ ω) (fun _ => 1) u
  have hm : Martingale M 𝓕 P := (stopped_driver_pair hB hBc hσ).1
  have hq : Martingale Q 𝓕 P := (stopped_driver_pair hB hBc hσ).2
  have hmc : ∀ ω, Continuous (M · ω) := fun ω =>
    (hBc ω).comp (continuous_id.min continuous_const)
  have he : Q = fun t ω => M t ω ^ 2 - ∫ u in (0 : ℝ)..t, α u ω := by
    funext t ω
    simp only [Q, α, integral_stopped_unit]
  have hα0 : ∀ u ω, 0 ≤ α u ω := by
    intro u ω
    unfold α cut
    split <;> norm_num
  have hαK : ∀ u ω, α u ω ≤ K := by
    intro u ω
    unfold α cut
    split
    · exact hk
    · exact zero_le_one.trans hk
  have hαm : ∀ ω, Measurable (α · ω) := fun ω => measurable_cut measurable_const
  have hK := zero_le_one.trans hk
  refine ⟨moving_ito hK hc hm hb hmc he hq hα0 hαK hαm hd hh hg hdK hhK hgK hp,
    moving_bracket hK hc hm hb hmc he hq hα0 hαK hαm hd hh hg hi hdK hhK hgK hiK hp
      (.of_forall fun ω => uniform_of_frozen (hgc ω) (hgσ · ω))
      (.of_forall fun ω => uniform_of_frozen ((hdc ω).pow 2)
        (fun t => congrArg (fun x : ℝ => x ^ 2) (hdσ t ω))) ?_⟩
  exact .of_forall fun ω => square_clock_stopped (hσK ω) (hdc ω) (hdK · ω) (hiσ · ω) (hI ω)

end IGBlueprint.Lib.N4_1
