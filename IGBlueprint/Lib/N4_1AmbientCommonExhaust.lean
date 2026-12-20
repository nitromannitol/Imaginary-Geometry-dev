import IGBlueprint.Lib.N4_1AmbientCommonAnnounce
import IGBlueprint.Lib.N4_1AmbientCommonLoss

/-! On the equivalent tilted law the two protected sequences exhaust
the same finite observation or swallow time. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE.Ito.GenCont
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous] {a s : ℝ≥0 → Ω → ℝ≥0}

theorem ambient_common_exhaust_stops
    (hQP : Q ≪ P)
    (ha : ∀ u, IsStoppingTime F (fun ω => (a u ω:WithTop ℝ≥0)))
    (ham : ∀ ω, Monotone (a · ω)) (hs : ∀ ω, StrictMono (s · ω))
    (hInv : ∀ u ω, s (a u ω) ω=u) (hInv' : ∀ t ω, a (s t ω) ω=t)
    (hac : ∀ ω, Continuous (a · ω)) (hsc : ∀ ω, Continuous (s · ω))
    {τ η : ℕ → Ω → ℝ≥0} {σ : Ω → ℝ≥0} {L M : Ω → ℝ≥0∞}
    (hτ : ∀ n, IsStoppingTime F (fun ω => (τ n ω:WithTop ℝ≥0)))
    (hη : ∀ n, IsStoppingTime (samplingFiltration ha ham) (fun ω => (η n ω:WithTop ℝ≥0)))
    (hτm : ∀ ω, Monotone (τ · ω)) (hηm : ∀ ω, Monotone (η · ω))
    (hτlim : ∀ᵐ ω ∂P, Tendsto (fun n => (τ n ω:ℝ≥0∞)) atTop (𝓝 (min (σ ω:ℝ≥0∞) (L ω))))
    (hηlim : ∀ᵐ ω ∂Q, Tendsto (fun n => (η n ω:ℝ≥0∞)) atTop (𝓝 (min (s (σ ω) ω:ℝ≥0∞) (M ω))))
    (hAlive : ∀ᵐ ω ∂Q, ∀ t<σ ω, (t:ℝ≥0∞)<L ω ↔ (s t ω:ℝ≥0∞)<M ω) :
    let loss := fun ω => (min (σ ω:ℝ≥0∞) (L ω)).toNNReal
    ∃ (ρ ξ : ℕ → Ω → ℝ≥0),
      (∀ n, IsStoppingTime F (fun ω => (ρ n ω:WithTop ℝ≥0))) ∧
      (∀ n, IsStoppingTime (samplingFiltration ha ham) (fun ω => (ξ n ω:WithTop ℝ≥0))) ∧
      Monotone ρ ∧ Monotone ξ ∧
      (∀ n ω, ρ n ω≤τ n ω ∧ ξ n ω≤η n ω ∧ ξ n ω=s (ρ n ω) ω) ∧
      (∀ᵐ ω ∂Q, Tendsto (fun n => ρ n ω) atTop (𝓝 (loss ω))) ∧
      (∀ᵐ ω ∂Q, Tendsto (fun n => ξ n ω) atTop (𝓝 (s (loss ω) ω))) := by
  intro loss
  have h1 : ∀ᵐ ω ∂Q, Tendsto (fun n => τ n ω) atTop (𝓝 (loss ω)) := by
    filter_upwards [hQP.ae_le hτlim] with ω hω
    simpa only [Function.comp_def,ENNReal.toNNReal_coe] using
      (ENNReal.tendsto_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))).comp hω
  have h2 : ∀ᵐ ω ∂Q, Tendsto (fun n => η n ω) atTop (𝓝 (s (loss ω) ω)) := by
    filter_upwards [hηlim,hAlive] with ω hω hA
    have he := ambient_common_loss_eq (hs ω) (fun u => hInv u ω) rfl hA
    rw [he]
    simpa only [Function.comp_def,ENNReal.toNNReal_coe] using
      (ENNReal.tendsto_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))).comp hω
  exact ambient_common_announcing_stops ha ham hs hInv hInv' hac hsc hτ hη
    (fun n m hnm ω => hτm ω hnm) (fun n m hnm ω => hηm ω hnm) h1 h2

end IGBlueprint.Lib.N4_1
