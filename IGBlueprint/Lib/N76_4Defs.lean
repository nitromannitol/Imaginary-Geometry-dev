import IGBlueprint.S76WeldingData
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Node 76.4, welding a diagonal bridge: the reversal of a bridge, removability of a seam and
measurability of the configuration. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4

/-- The bead field reflected by `w ↦ iπ - w`, which exchanges both ends and both shores. -/
def turnBead (B : QuantumBead) : QuantumBead := { B with field := stripShore B.field .left }

/-- Reversal of a bridge of duration `T`. -/
def revBeads (T : ℝ) (D : BeadSequence) : BeadSequence := fun n => (T - (D n).1, turnBead (D n).2)

/-- Every homeomorphism of the sphere conformal off `K` is conformal. -/
def SeamRemovable (K : Set Sph) : Prop :=
  ∀ Φ : Sph ≃ₜ Sph,
    (∀ z : ℂ, pt z ∉ K → Φ (pt z) ≠ pole → DifferentiableAt ℂ (localCoord Φ) z) →
    ∀ z : ℂ, Φ (pt z) ≠ pole → DifferentiableAt ℂ (localCoord Φ) z

theorem measurable_beadField : Measurable fun B : QuantumBead => B.field :=
  (comap_measurable fun B : QuantumBead => (B.strip, B.field, B.bank)).snd.fst

theorem measurable_beadPoint (n : ℕ) :
    Measurable fun D : BeadSequence => ((D n).1, (D n).2.field) :=
  (measurable_fst.comp (measurable_pi_apply n)).prodMk
    (measurable_beadField.comp (measurable_snd.comp (measurable_pi_apply n)))

theorem configuration_apply (t : ℝ) (D : BeadSequence) {s : Set (ℝ × Fld quantumStrip)}
    (hs : MeasurableSet s) :
    bridgeConfiguration t D s = ∑' n, (if (D n).1 ∈ Ioo 0 t then
      s.indicator (1 : ℝ × Fld quantumStrip → ℝ≥0∞) ((D n).1, (D n).2.field) else 0) := by
  rw [bridgeConfiguration, Measure.sum_apply _ hs]
  refine tsum_congr fun n => ?_
  split
  · exact Measure.dirac_apply' _ hs
  · rfl

theorem config_measurable (t : ℝ) : Measurable (bridgeConfiguration t) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [configuration_apply t _ hs]
  refine Measurable.tsum fun n => Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_Ioo.preimage (measurable_fst.comp (measurable_pi_apply n))
  · exact (measurable_one.indicator hs).comp (measurable_beadPoint n)

end IGBlueprint.Lib.N76_4
