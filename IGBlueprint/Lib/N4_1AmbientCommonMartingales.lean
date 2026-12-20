import IGBlueprint.Lib.N4_1AmbientClockDeriv
import IGBlueprint.Lib.N4_1AmbientBrownianStop
import IGBlueprint.Lib.N2_2Act4

/-! Localizing the common pair at a smaller original stop preserves its
mixed martingale and gives the genuine stopped image Brownian read. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory InteractingSLE InteractingSLE.Ito.GenCont
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Integrand
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {σ ρ : Ω → ℝ≥0}
    {M B G D : ℝ≥0 → Ω → ℝ} {s a : ℝ≥0 → Ω → ℝ≥0}

theorem ambient_common_stopped_read
    (hInv : ∀ u ω, s (a u ω) ω=u)
    (hs : ∀ ω, StrictMono (s · ω))
    (hρ : ∀ ω, ρ ω≤σ ω)
    (hGB : ∀ ω t, t≤σ ω → G t ω=B (s t ω) ω) :
    readAt (stoppedProcess G (stopE ρ)) a =
      stoppedProcess B (stopE (fun ω => s (ρ ω) ω)) := by
  funext t ω
  change G (min (a t ω) (ρ ω)) ω=B (min t (s (ρ ω) ω)) ω
  rw [hGB ω _ ((min_le_right _ _).trans (hρ ω))]
  congr 1
  rw [(hs ω).monotone.map_min,hInv]

theorem ambient_common_stopped_martingales [IsProbabilityMeasure P]
    (hM : IsFilteredBrownianReal F M P) (hMc : ∀ ω, Continuous (M · ω))
    (hG : Martingale G F P) (hGc : ∀ ω, Continuous (G · ω))
    (hD : ∀ ω, Continuous (D · ω))
    (hcross : Martingale (fun t ω => G t ω*M (min t (σ ω)) ω-
      ∫ u in (0:ℝ)..((min t (σ ω):ℝ≥0):ℝ),D u.toNNReal ω) F P)
    (hρ : IsStoppingTime F (stopE ρ)) (hle : ∀ ω, ρ ω≤σ ω) :
    IsSqMart F P (stoppedProcess M (stopE ρ)) (clockA (stopE ρ)) ∧
    Martingale (stoppedProcess G (stopE ρ)) F P ∧
    Martingale (fun t ω => stoppedProcess M (stopE ρ) t ω*stoppedProcess G (stopE ρ) t ω-
      ∫ u in (0:ℝ)..((min t (ρ ω):ℝ≥0):ℝ),D u.toNNReal ω) F P := by
  refine ⟨ambient_continuous_brownian_sqMart hM hMc hρ,
    Martingale.stoppedProcess_of_rightContinuous hG (fun ω t => (hGc ω).continuousWithinAt) hρ,?_⟩
  have hc (ω : Ω) : Continuous fun t : ℝ≥0 => G t ω*M (min t (σ ω)) ω -
      ∫ u in (0:ℝ)..((min t (σ ω):ℝ≥0):ℝ),D u.toNNReal ω := by
    have hDc : Continuous (fun u : ℝ => D u.toNNReal ω) := (hD ω).comp continuous_real_toNNReal
    exact ((hGc ω).mul ((hMc ω).comp (continuous_id.min continuous_const))).sub
      ((intervalIntegral.differentiable_integral_of_continuous hDc).continuous.comp
        (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))
  have hm := Martingale.stoppedProcess_of_rightContinuous hcross
    (fun ω t => (hc ω).continuousWithinAt) hρ
  convert hm using 1
  funext t ω
  change M (min t (ρ ω)) ω*G (min t (ρ ω)) ω-
      (∫ u in (0:ℝ)..((min t (ρ ω):ℝ≥0):ℝ),D u.toNNReal ω) =
    G (min t (ρ ω)) ω*M (min (min t (ρ ω)) (σ ω)) ω-
      ∫ u in (0:ℝ)..((min (min t (ρ ω)) (σ ω):ℝ≥0):ℝ),D u.toNNReal ω
  rw [min_eq_left ((min_le_right _ _).trans (hle ω)),mul_comm]

end IGBlueprint.Lib.N4_1
