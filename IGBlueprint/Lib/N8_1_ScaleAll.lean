import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_FireLaw

/-! An alignment of two fires is a scaling of the whole driver. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1StageAlign

open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont


/-- `b` is the dilation of `a` by `d`, for all times. -/
structure ScaledHit (w v : Word) (a b : Stage) (d : ℝ≥0) : Prop where
  pos : 0 < d
  life : b.life = (d : ℝ≥0∞)^2 * a.life
  eta : ∀ t : ℝ≥0, b.η (d^2*t) = (d : ℂ) * a.η t
  driver : ∀ t : ℝ≥0, b.W (d^2*t) = d * a.W t
  label : ∀ s i, position w s i ≠ 0 → a.path.finish = realPt (position w s i) →
    position v s i = (d : ℝ) * position w s i

theorem ScaleAll {k : ℝ} {s : Side} {w v : Word} {a b : Stage}
    (ha : FireOK k s w a) (hb : FireOK k s v b)
    {ε : ℝ} (h : AlignAt w v ε a b) :
    ∃ d : ℝ≥0, |(d : ℝ) - 1| ≤ ε ∧ ScaledHit w v a b d := by
  obtain ⟨d, hd, he, -, hl, ht, hlab⟩ := h
  obtain ⟨hga, -, -, -, -, -, -, -, hfa⟩ := ha
  obtain ⟨hgb, -, -, -, -, -, -, -, hfb⟩ := hb
  have late : ∀ t : ℝ≥0, ¬ (t : ℝ≥0∞) ≤ a.life →
      a.life = (a.life.toNNReal : ℝ≥0∞) ∧ a.life ≤ (t : ℝ≥0∞) ∧
      b.life = ((d^2 * a.life.toNNReal : ℝ≥0) : ℝ≥0∞) ∧
      b.life ≤ ((d^2 * t : ℝ≥0) : ℝ≥0∞) := by
    intro t h
    have h' : a.life < (t : ℝ≥0∞) := not_le.1 h
    have hfin : a.life ≠ ⊤ := ne_top_of_lt h'
    have hT : a.life = (a.life.toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin).symm
    have hbT : b.life = ((d^2 * a.life.toNNReal : ℝ≥0) : ℝ≥0∞) := by
      rw [hl, ENNReal.coe_mul, ENNReal.coe_pow, ← hT]
    refine ⟨hT, h'.le, hbT, ?_⟩
    rw [hbT, ENNReal.coe_le_coe]
    have : a.life.toNNReal ≤ t := by
      rw [← ENNReal.coe_le_coe, ← hT]; exact h'.le
    gcongr
  have hTle : (a.life.toNNReal : ℝ≥0∞) ≤ a.life := ENNReal.coe_toNNReal_le_self
  refine ⟨d, he, hd, hl, fun t => ?_, fun t => ?_, hlab⟩
  · by_cases h : (t : ℝ≥0∞) ≤ a.life
    · exact (ht t h).1
    obtain ⟨-, hat, hbT, hbt⟩ := late t h
    rw [hgb.2.2.1 _ hbt, hbT, ENNReal.toNNReal_coe, (ht _ hTle).1, hga.2.2.1 t hat]
  · by_cases h : (t : ℝ≥0∞) ≤ a.life
    · exact (ht t h).2
    obtain ⟨-, hat, hbT, hbt⟩ := late t h
    rw [(hfb.2.2.2 _ hbt).1, hbT, ENNReal.toNNReal_coe, (ht _ hTle).2, (hfa.2.2.2 t hat).1]

end IGBlueprint.Lib.N8_1StageAlign
