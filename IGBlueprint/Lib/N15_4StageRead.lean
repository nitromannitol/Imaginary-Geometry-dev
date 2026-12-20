import IGBlueprint.Lib.N4_6RestartGen
import IGBlueprint.Lib.N5_2Q

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4
open IGBlueprint InteractingSLE N2_3KK N4_6Gen N4_6LandingStop N4_6RestartGen

/-- On the actual alive interval the canonical measurable driving stage
recovers the given generating trace, rather than drawing a fresh path. -/
theorem ae_stage_read {Ω : Type} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℝ} (hk : 0<k) {w : Word} (hw : w.ordered)
    {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    {h : Ω → HField} {η : Ω → ℝ≥0 → ℂ}
    (hC : IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P F W VL VR B ζ h)
    (hgen : ∀ᵐ ω ∂P, IsGeneratingTrace (fun t=>W t ω) (ζ ω) (η ω)) :
    ∀ᵐ ω ∂P, let a := stageOfC w W VL VR ζ ω
      a ∈ Gen ∧ (∀ t : ℝ≥0,(t:ℝ≥0∞)≤ζ ω → a.η t=η ω t) ∧
        ∀ t : ℝ≥0,(t:ℝ≥0∞)<ζ ω → a.W t=W t ω := by
  filter_upwards [ae_stageOfC_gen hk hw hC,ae_good_stageOfC hk hC,hgen,hC.1.2.2.2.2] with ω hG hgood hη hp
  let a := stageOfC w W VL VR ζ ω
  have he (t : ℝ≥0) (ht : (t:ℝ≥0∞)<ζ ω) : a.W t=W t ω := (hgood.2.2 t ht).1
  have hdt := congrArg Prod.snd (LP.drivingTrace_eq hη hp.2.2.2.1 hp.1 he)
  have hcap : a.η=fun t : ℝ≥0 =>η ω (min (t:ℝ≥0∞) (ζ ω)).toNNReal := by
    change StageLaw.creg (LP.drivingTrace (ζ ω,a.W)).2=_
    rw [hdt,StageLaw.creg_eq (Exist.continuous_trace_min hη.2.1)]
  refine ⟨hG,fun t ht=>?_,he⟩
  rw [hcap]
  change η ω (min (t:ℝ≥0∞) (ζ ω)).toNNReal=η ω t
  rw [min_eq_left ht,ENNReal.toNNReal_coe]

end IGBlueprint.Lib.N15_4
