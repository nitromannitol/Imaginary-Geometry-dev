import IGBlueprint.Lib.N21_3CutGap
import IGBlueprint.Lib.N20_0GapInvariant

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N20_0 OneRad

theorem ae_actual_gap_pullback {p : Seed} (hp : p.good) (hu : uu p≠0)
    {J : Measure (PlanePair p)} (hJ : PlanePrescription p J) :
    ∀ᵐ x∂J,x.1.X=entranceGap p.q p.ρ p.μ (actualNoise p) x := by
  haveI := hJ.1
  have hB (n : ℕ) : IsBrownianReal (entranceIncrement (actualNoise p) n) J :=
    (actualNoise_cut hp hJ (-(n:ℝ))).1
  have hG := ae_all_iff.2 fun n : ℕ=>ae_actual_gap_cut hp hu hJ (-(n:ℝ))
  filter_upwards [hG,
    ae_entranceGapApprox_family (q:=p.q) (μ:=p.μ) hp.2 (measurable_actualNoise p) (continuous_actualNoise p) hB,
    ae_entranceGap_uniform (q:=p.q) (μ:=p.μ) hp.2 (measurable_actualNoise p) (continuous_actualNoise p) hB]
    with x hG hFam hConv
  have hY : GapPullbackFamily p.q p.ρ p.μ (fun r=> -actualNoise p r x) (fun _=>x.1.X) := by
    apply gapPullbackFamily_of_starts
    intro n
    have h := OneRad.gapEq_of_goodGap (hG n).1 (by simp)
    convert h using 1
    funext t
    ring
  exact (gapPullback_unique hp.2 hFam hY
    (fun t=>(hConv.2.2 t).tendsto_at (mem_Ici.2 le_rfl)) (fun _=>tendsto_const_nhds)).symm

end IGBlueprint.Lib.N21_3
