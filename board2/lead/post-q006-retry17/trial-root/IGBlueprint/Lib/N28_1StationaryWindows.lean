import IGBlueprint.Lib.N23_1StationaryFrontier
import IGBlueprint.Lib.N23_1StationaryLawLift

/-! Transfer the actual rational short-window data to the original
stationary whole-plane ray, through the existing measurable entrance
version and its exact measurable left inverse. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real ENNReal

namespace IGBlueprint.Lib.N28_1StationaryWindows
open N23_1 N20_0 RadTransfer QuantumZipper.RS

/-- All rational cuts retain their full actual relative windows and
strictly separated rational future force gaps. -/
theorem ae_actual_windows {p : Seed} (hp : p.good) (hq : p.q<4) :
    ∀ᵐ e∂p.rayLaw,∀ s : ℚ,let g : Angle := fun r=>2*π-e.X ((s:ℝ)+r)
      LocalWindowFull (e.inward s).W g ∧ (∀ a : ℚ,0≤a → g ((a:ℝ).toNNReal)∈Ioo 0 (2*π)) := by
  obtain ⟨W,hWp,hB,hW₀⟩ := exists_wiener
  letI : IsProbabilityMeasure W := hWp
  letI : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_probability
  let P := (W.prod W).prod circleAngleLaw
  obtain ⟨R,hm,hc,he,hLeft,hg⟩ := exists_entranceRay_version (μ:=p.μ) hp.1 hp.2 hB hW₀
  have hL := entranceRay_planeLaw hp.1 hp.2 hB hW₀ hm hc he hg
  have hEq : p.rayLaw=P.map R := planeLaw_unique hp.1 hp.2 (N24_5.planeLaw_rayLaw hp) hL
  have hBr := isBrownianReal_entranceIncrement hB.toIsPreBrownianReal
  have hgood := ae_phaseDriver_window_data (μ:=p.μ) ⟨hp.1,hq⟩ hp.2 measurable_bilateralNoise continuous_bilateralNoise hBr
    (fun ω=>by simp [bilateralNoise,canonBM0_zero])
  have hfst : MeasurePreserving (Prod.fst : EntranceSample→CPath×CPath) P (W.prod W) := measurePreserving_fst
  have hraw : ∀ᵐ ω∂P,∀ s : ℚ,let e := rawEntranceRay p.q p.ρ p.μ ω
      let g : Angle := fun r=>2*π-e.X ((s:ℝ)+r)
      LocalWindowFull (e.inward s).W g ∧ (∀ a : ℚ,0≤a → g ((a:ℝ).toNNReal)∈Ioo 0 (2*π)) := by
    filter_upwards [ae_of_ae_map hfst.measurable.aemeasurable (hfst.map_eq.symm ▸ hgood)] with ω hω
    intro s
    exact (hω (phaseAngle ω.2) s).2.2.2
  have hread := measurable_readEntranceSample p.q p.ρ p.μ
  let E := {a : PlaneRay | (Continuous a.U ∧ Continuous a.η) ∧ Continuous a.X ∧ R (readEntranceSample p.q p.ρ p.μ a)=a}
  have hEm : MeasurableSet E := measurableSet_plane_fixed (hm.comp hread) (fun a=>hc _)
  rw [hEq]
  apply RadTransfer.ae_map_of_leftInverse hm hread hEm (fun _ h=>h.2.2) ?_ ?_
  · filter_upwards [hLeft] with ω hω
    exact ⟨⟨(hc ω).1,(hc ω).2,by rw [hω]⟩,hω⟩
  · filter_upwards [hraw,he] with ω hω hh
    rwa [hh]

end IGBlueprint.Lib.N28_1StationaryWindows

#print axioms IGBlueprint.Lib.N28_1StationaryWindows.ae_actual_windows
