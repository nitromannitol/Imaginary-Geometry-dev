import IGBlueprint.Lib.N29_12FinRead
import IGBlueprint.Lib.N27_5SeedFields
import IGBlueprint.Lib.N22_1FinExistsExit
import IGBlueprint.Lib.N28_3ReplicaFamily
import IGBlueprint.Lib.N42_4FinBsm
import IGBlueprint.Lib.N21_3Char

/-! # Reading one path in the whole plane

The path up to its first exit from a travel disc is a function of the field on
the collar, and the record at a cut does not see the lift of the angle. -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_12Fin

/-- The record at the cut does not see the lift of the angle. -/
theorem record_noLift (e : PlaneRay) (ρ t : ℝ) : (e.noLift t).record ρ t = e.record ρ t := by
  rw [IGBlueprint.Lib.N21_3.record_eq (e.noLift t) ρ le_rfl,
    IGBlueprint.Lib.N21_3.record_eq e ρ le_rfl]
  simp only [IGBlueprint.Lib.N21_3.recMap, PlaneRay.record,
    IGBlueprint.Lib.N42_4Fin.past_noLift]

/-- **The reading of the path from the collar field.** -/
theorem plane_read {k : ℝ} (hk : flowing k) (hG : PlaneGraph (sd k)) (d : TravelDisk) (w : ℂ)
    (hP : Pr (around d.inside w) (around d.collar w))
    (hW : properData (around d.outer w) fun _ => 0)
    (hO : insideCompactly (around d.collar w) (around d.outer w)) :
    ∀ᵐ x ∂entrance (sd k),
      d.graph k w (x.2.part (around d.collar w)) = x.1.exitPath (around d.inside w) := by
  have hg := spc_graph hk hG d hP hW hO
  have hl := spc_lg hk hG hP hW hO
  have h1 := ae_eq_plane hk hP hW hO hg.1 hl.1 hg.2 hl.2 0 0
  have hs : (sd k).good := good hk
  have hr := IGBlueprint.Lib.N21_2.seed_r_pos hs
  unfold plaw at h1
  rw [IGBlueprint.Lib.N28_3.plane_background_law hs] at h1
  have h2 := ae_of_ae_map (IGBlueprint.Lib.N21_2.measurable_rep hr).aemeasurable h1
  have h3 : ∀ᵐ y ∂wpField (sd k).r, d.graph k w (y.part (around d.collar w))
      = lg hk hG (around d.inside w) (around d.collar w) (y.part (around d.collar w)) := by
    filter_upwards [h2] with y hy
    have e : nf (sd k).r 0 0 y.rep = y := by
      unfold nf
      rw [IGBlueprint.Lib.N27_5.moveField_zero_window, IGBlueprint.Lib.N21_2.reduce_rep hr]
    rwa [e] at hy
  rw [← IGBlueprint.Lib.N22_1Fin.entrance_snd hs] at h3
  have h4 := ae_of_ae_map measurable_snd.aemeasurable h3
  filter_upwards [h4, ae_lg hk hG hP] with x a b
  rw [a, b]

end IGBlueprint.PrintedP5
