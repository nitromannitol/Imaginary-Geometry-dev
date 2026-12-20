import IGBlueprint.Lib.N20_0RandomGap
import IGBlueprint.Lib.N22_1ExtendAngles

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N20_0 OneRad OneLaw RadTransfer RMk QuantumZipper.RS

/-- A continuous Borel version of the canonical gap solution, including
the exceptional inputs on which the canonical solver has no certificate. -/
def canonicalGapVersion (q ρ μ : ℝ) (z : ℝ×CPath) : Angle :=
  if z∈canonicalGapEvent q ρ μ then gapPath q ρ μ z.1 canonBM0 z.2 else fun _=>z.1

theorem continuous_canonicalGapVersion {q ρ μ : ℝ} (hρ : -2<ρ) (z : ℝ×CPath) :
    Continuous (canonicalGapVersion q ρ μ z) := by
  unfold canonicalGapVersion
  split_ifs with hz
  · exact (goodGap_of_canonicalGapEvent hρ hz).1
  · exact continuous_const

theorem canonicalGapVersion_zero {q ρ μ : ℝ} (hρ : -2<ρ) (z : ℝ×CPath) :
    canonicalGapVersion q ρ μ z 0=z.1 := by
  unfold canonicalGapVersion
  split_ifs with hz
  · simpa [canonBM0_zero,cotInt_zero] using (goodGap_of_canonicalGapEvent hρ hz).2.2.2 0
  · rfl

theorem measurable_canonicalGapVersion {q ρ μ : ℝ} (hq : 0<q) (hρ : -2<ρ) (t : ℝ≥0) :
    Measurable (fun z : ℝ×CPath=>canonicalGapVersion q ρ μ z t) := by
  have he : (fun z : ℝ×CPath=>canonicalGapVersion q ρ μ z t)=
      (fun z=>if z∈canonicalGapEvent q ρ μ then gapPath q ρ μ z.1 canonBM0 z.2 t else z.1) := by
    funext z
    by_cases hz:z∈canonicalGapEvent q ρ μ <;> simp only [canonicalGapVersion,hz,if_true,if_false]
  rw [he]
  exact Measurable.ite (measurableSet_canonicalGapEvent (μ:=μ) hq hρ)
    (measurable_gapPath2 (μ:=μ) (q:=q) measurable_canonBM0 continuous_canonBM0 hq hρ t) measurable_fst

attribute [local irreducible] canonicalGapVersion

theorem measurable_canonicalGapVersion_eval {q ρ μ : ℝ} (hq : 0<q) (hρ : -2<ρ) :
    Measurable (fun z : (ℝ×CPath)×ℝ≥0=>canonicalGapVersion q ρ μ z.1 z.2) := by
  have hm : Measurable (Function.uncurry (fun t : ℝ≥0=>fun z : ℝ×CPath=>canonicalGapVersion q ρ μ z t)) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun z : ℝ×CPath => continuous_canonicalGapVersion (q:=q) (μ:=μ) hρ z)
      (fun t : ℝ≥0 => measurable_canonicalGapVersion (μ:=μ) hq hρ t)
  exact hm.comp measurable_swap

end IGBlueprint.Lib.N22_1
