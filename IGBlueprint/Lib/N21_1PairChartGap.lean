import IGBlueprint.Lib.N21_1PairMarkovGiven
import IGBlueprint.Lib.RadialChordalGirs
import IGBlueprint.Lib.ChartRad

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.ChartPath IGBlueprint.Lib.ChartProc

theorem radial_solves_gap_range {q μ : ℝ} {a : CircleWord} {R : Radial} {B : Angle}
    (hR : R.solves q μ a B) (i : a.Idx) (t : ℝ≥0) : R.gap a i t∈Icc 0 (2*π) := by
  by_cases ht : (t:ℝ≥0∞) ≤ R.life
  · exact ((ordered_cut_iff a R t).1 (hR.2 t ht).1).2 i
  · have hl : R.life ≤ (t:ℝ≥0∞) := le_of_not_ge ht
    have hn : R.life≠⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hl
    have he := hR.1.2.2.2 t hl
    have hh := ((ordered_cut_iff a R R.life.toNNReal).1 (hR.2 _ (ENNReal.coe_toNNReal hn).le).1).2 i
    simpa only [Radial.gap,he.1,he.2 i.val] using hh

/-- Each original radial label supplies exactly the real-time gap data
required by the existing marked chordal chart. The velocities remain
integrable even when the label touches either end of the lifted cut. -/
theorem radial_solves_gapOn {q μ : ℝ} {a : CircleWord} {R : Radial} {B : Angle}
    (hR : R.solves q μ a B) (i : a.Idx) {T : ℝ≥0}
    (hT : (T:ℝ≥0∞) ≤ R.life) {w : ℝ → ℝ}
    (hw : ∀ r∈Icc (0:ℝ) T,w r=R.W r.toNNReal) :
    GapOn w (fun r => R.gap a i r.toNNReal) T := by
  have hc : Continuous (R.gap a i) := ((hR.1.2.1 i.val).add continuous_const).sub hR.1.1
  have hN := ((hR.2 T hT).2.2.1 i).1
  refine ⟨hc.comp continuous_real_toNNReal,fun r => radial_solves_gap_range hR i r.toNNReal,?_,?_,?_,?_⟩
  · intro r hr
    have ht : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hr.2
    have hv := ((hR.2 r.toNNReal ((ENNReal.coe_le_coe.2 ht).trans hT)).2.2.1 i).2
    have hzero := ((hR.2 0 (zero_le.trans hT)).2.2.1 i).2
    have hzero' : R.V i.val 0=a.v i := by simpa [cotInt] using hzero
    have hI : (∫ v in (0:ℝ)..r, kg (fun u => R.gap a i u.toNNReal) v)=cotInt (R.gap a i) r.toNNReal := by
      simp only [kg,cotInt,Real.coe_toNNReal _ hr.1]
    rw [hw r hr,hw 0 ⟨le_rfl,T.2⟩,hI]
    simp only [Real.toNNReal_zero,Radial.gap]
    rw [hv,hzero']
    ring
  · exact (ae_restrict_iff' measurableSet_Icc).1 hN.1
  · exact GapContraction.intervalIntegrable_cot hc hN
  · exact IGBlueprint.Lib.ChartRad.intervalIntegrable_csc hc hN

end IGBlueprint.Lib.N21_1Pair
