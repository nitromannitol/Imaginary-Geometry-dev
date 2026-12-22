import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N22_1PlaneExit
import IGBlueprint.Lib.N22_1Exhaust
import IGBlueprint.Lib.N26_3_MoveTrace

/-! 26.3: measurability of translated codes and of the exit path. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

def shiftCode (z : ℂ) (Z : OpenPath) : OpenPath := fun n => (Z n).map (translate z)

private theorem translate_cancel (z : ℂ) : translate (-z) ∘ translate z = id := by
  funext s
  induction s using OnePoint.rec with
  | infty => rfl
  | coe w => simp [translate, atInfinity, OnePoint.map_some]

theorem shift_code (z : ℂ) :
    Measurable (shiftCode z) ∧ Function.LeftInverse (shiftCode (-z)) (shiftCode z) := by
  have hmeas : Measurable (shiftCode z) := measurable_pi_iff.2 fun n =>
    (N61_1.measurable_cmap (N30_2Trace.continuous_translate z)).comp (measurable_pi_apply n)
  refine ⟨hmeas, fun Z => ?_⟩
  funext n
  show ((Z n).map (translate z)).map (translate (-z)) = Z n
  rw [N61_1.map_comp_curve (N30_2Trace.continuous_translate z)
    (N30_2Trace.continuous_translate (-z)), translate_cancel, N61_1.map_id_curve]

theorem exit_read {p : Seed} {U V : Window} {m : ℂ → ℝ}
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J) :
    AEMeasurable (fun x : ExitPair U => x.1.exitPath V) J := by
  have hc := N22_1.exit_continuous hJ
  have ht : AEMeasurable (fun x : ExitPair U => x.1.exitTime V) J :=
    N22_1.aemeasurable_exitTime measurable_fst hc V
  have hm := N22_1.measurable_prefixRead.comp_aemeasurable
    (ht.prodMk measurable_fst.aemeasurable)
  refine hm.congr ?_
  filter_upwards [hc, hJ.2.1] with x hx h2
  exact N22_1.prefixRead_eq (N22_1.prefixRegular_of_cont hx h2.2.1.1.1) _

end IGBlueprint.Lib.N26_3
