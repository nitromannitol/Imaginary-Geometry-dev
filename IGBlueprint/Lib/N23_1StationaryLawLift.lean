import IGBlueprint.Lib.N23_1StationaryFrontier
import IGBlueprint.Lib.N23_1WholePlaneLift
import IGBlueprint.Lib.N23_1SeedAvoid

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib N20_0 RadTransfer QuantumZipper.RS

/-- The actual frozen whole-plane law has injective normalized radial
cover strands at all rational inward restarts. The event is transferred
through the measurable entrance version and its measurable left inverse. -/
theorem ae_inward_frontiers_rayLaw {p : Seed} (hp : p.good) (hq : p.q < 4) :
    ∀ᵐ e ∂p.rayLaw, ∀ (a : ℚ) (N : ℕ), InjOn (radialCoverTip (e.inward a).W) (Icc 0 (N : ℝ≥0)) := by
  obtain ⟨W,hWp,hB,hW₀⟩ := exists_wiener
  letI : IsProbabilityMeasure W := hWp
  letI : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_probability
  let P := (W.prod W).prod circleAngleLaw
  obtain ⟨R,hm,hc,he,hLeft,hg⟩ := exists_entranceRay_version (μ := p.μ) hp.1 hp.2 hB hW₀
  have hL := entranceRay_planeLaw hp.1 hp.2 hB hW₀ hm hc he hg
  have hEq : p.rayLaw = P.map R := planeLaw_unique hp.1 hp.2 (N24_5.planeLaw_rayLaw hp) hL
  have hBr := isBrownianReal_entranceIncrement hB.toIsPreBrownianReal
  have hgood := ae_phaseDriver_frontiers (μ := p.μ) ⟨hp.1,hq⟩ hp.2 measurable_bilateralNoise continuous_bilateralNoise hBr
    (fun ω => by simp [bilateralNoise,canonBM0_zero])
  have hfst : MeasurePreserving (Prod.fst : EntranceSample → CPath × CPath) P (W.prod W) := measurePreserving_fst
  have hraw : ∀ᵐ ω ∂P, ∀ (a : ℚ) (N : ℕ), InjOn (radialCoverTip ((rawEntranceRay p.q p.ρ p.μ ω).inward a).W) (Icc 0 (N : ℝ≥0)) := by
    filter_upwards [ae_of_ae_map hfst.measurable.aemeasurable (hfst.map_eq.symm ▸ hgood)] with ω hω
    intro a N
    exact (hω (phaseAngle ω.2) a N).lift_inj
  have hread := measurable_readEntranceSample p.q p.ρ p.μ
  let E := {a : PlaneRay | (Continuous a.U ∧ Continuous a.η) ∧ Continuous a.X ∧ R (readEntranceSample p.q p.ρ p.μ a) = a}
  have hEm : MeasurableSet E := measurableSet_plane_fixed (hm.comp hread) (fun a => hc _)
  rw [hEq]
  apply RadTransfer.ae_map_of_leftInverse hm hread hEm (fun _ h => h.2.2) ?_ ?_
  · filter_upwards [hLeft] with ω hω
    exact ⟨⟨(hc ω).1,(hc ω).2,by rw [hω]⟩,hω⟩
  · filter_upwards [hraw,he] with ω hω hh
    rwa [hh]

/-- The full stationary plane trace in the flowing weight range has a
continuous injective logarithmic lift on the original real clock. -/
theorem ae_simple_logLift_rayLaw {p : Seed} (hp : p.good) (hq : p.q < 4) :
    ∀ᵐ e ∂p.rayLaw, ∃ l : ℝ → ℂ, Continuous l ∧ Function.Injective l ∧ ∀ t, Complex.exp (l t) = e.η t := by
  filter_upwards [(N24_5.planeLaw_rayLaw hp).2.1,ae_nonzero_rayLaw hp,ae_inward_frontiers_rayLaw hp hq] with e hg hn hf
  exact simple_logLift_of_periodic_frontiers hg.1 hn hf

end IGBlueprint.Lib.N23_1
