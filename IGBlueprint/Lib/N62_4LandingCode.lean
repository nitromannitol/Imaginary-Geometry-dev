import IGBlueprint.Lib.N4_6LandingStop
import InteractingSLE.Spec.Sec7.LocalExtNRef

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open InteractingSLE N4_6LandingStop Coupling

/-- The open-level landing cut, read using only rational time evaluations. -/
def landingHitCode (q : ℝ≥0) (ε : ℝ) (a : Stage) : ℝ≥0∞ :=
  ⨅ d : ℚ≥0, if ((d:ℝ≥0):ℝ≥0∞)<a.life ∧ landCost a q d<ε then ((d:ℝ≥0):ℝ≥0∞) else ⊤

theorem measurable_landingHitCode (q : ℝ≥0) (ε : ℝ) : Measurable (landingHitCode q ε) := by
  unfold landingHitCode
  apply Measurable.iInf
  intro d
  have hm : Measurable fun a : Stage => landCost a q d := by
    unfold landCost
    exact ((Complex.continuous_im.measurable.comp (PathMeasurable.measurable_eta_at d)).abs).add measurable_const
  exact Measurable.ite ((measurableSet_lt measurable_const PathMeasurable.measurable_life).inter
    (measurableSet_lt hm measurable_const)) measurable_const measurable_const

theorem landingHitCode_eq {a : Stage} (ha : Continuous a.η) (q : ℝ≥0) (ε : ℝ) :
    landingHitCode q ε a=(hitBelow (landCost a q) a.life ε : ℝ≥0∞) := by
  have hcont : Continuous (landCost a q) := by
    unfold landCost
    exact ((continuous_abs.comp (Complex.continuous_im.comp ha)).add
      ((continuous_const.sub NNReal.continuous_coe).max continuous_const))
  apply le_antisymm
  · by_contra hn
    obtain ⟨t,ht,hgt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (lt_of_not_ge hn)
    have ht' : hitBelow (landCost a q) a.life ε < (t : WithTop ℝ≥0) := ht
    obtain ⟨d,⟨r,rfl⟩,hdt,hdζ,hf⟩ := (hitBelow_lt_iff hcont.continuousOn
      LocalExt.dense_range_coe_nnrat t).1 ht'
    have hle := iInf_le (fun d : ℚ≥0=>if ((d:ℝ≥0):ℝ≥0∞)<a.life ∧ landCost a q d<ε then ((d:ℝ≥0):ℝ≥0∞) else ⊤) r
    rw [if_pos ⟨hdζ,hf⟩] at hle
    exact hgt.not_ge (hle.trans (ENNReal.coe_le_coe.2 hdt.le))
  · apply le_iInf
    intro d
    split_ifs with h
    · exact hitBelow_le h.1 h.2
    · exact le_top

/-- The actual countable capped landing clock on continuous stages has a
total Borel read on the space of stage codes. -/
def landingCode (q N : ℝ≥0) (a : Stage) : ℝ≥0 :=
  (min (⨆ n : ℕ,landingHitCode q (1/((n:ℝ)+1)) a) N).toNNReal

theorem measurable_landingCode (q N : ℝ≥0) : Measurable (landingCode q N) :=
  ((Measurable.iSup fun n : ℕ=>measurable_landingHitCode q (1/((n:ℝ)+1))).min measurable_const).ennreal_toNNReal

theorem landingCode_eq {a : Stage} (ha : Continuous a.η) (q N : ℝ≥0) :
    landingCode q N a=landingStopN a q N := by
  unfold landingCode landingStopN landingStopE
  simp only [landingHitCode_eq ha]

end IGBlueprint.Lib.N62_4
