import IGBlueprint.Lib.N22_1CutContinuity
import IGBlueprint.Lib.N22_1PosteriorRead
import IGBlueprint.Lib.N22_1PosteriorMix

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0

theorem exit_continuous {p : Seed} {U V : Window} {m : ℂ→ℝ} {J : Measure (ExitPair U)}
    (hJ : ExitPrescription p m V J) : ∀ᵐ x∂J,x.1∈planeCont := by
  filter_upwards [hJ.2.1] with x hx
  exact continuous_stopped_plane hx.1 hx.2.1

theorem posterior_of_exit {p : Seed} {U V : Window} {m : ℂ→ℝ} {J : Measure (ExitPair U)}
    (hJ : ExitPrescription p m V J) {τ : PlaneRay→ℝ} (hτ : exitStop V J τ) :
    posterior J τ := by
  haveI := hJ.1.1
  have hτm := hτ.1.1.comp_measurable (measurable_fst : Measurable (Prod.fst : ExitPair U→PlaneRay))
  have hc := exit_continuous hJ
  have hF := hτm.prodMk (aemeasurable_noLift measurable_fst hc hτm)
  have hB := aemeasurable_index measurable_fst hc hτm
  exact posterior_mix hF hB (measurable_snd : Measurable (Prod.snd : ExitPair U→Fld U)).aemeasurable

end IGBlueprint.Lib.N22_1
