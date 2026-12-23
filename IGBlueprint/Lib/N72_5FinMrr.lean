import IGBlueprint.Lib.N72_5FinDefs
import IGBlueprint.Lib.N72_4FinMiu

/-!
# Node 72.5: `MirrorStep`

From `N72_4Fin.mirror_law` (the law of the reflected pair) and `N72_3Fin.rev_eq`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib

/-- **`MirrorStep`.** -/
theorem mirrorStep : MirrorStep := by
  intro p hp hq A hA
  have hm : Measurable fun x : DiskPair => (N72_3Fin.mirN (markedWord p).data.length x.1, N72_4Fin.mf (3 * period (dual p.K) / 2) x.2) :=
    ((N72_3Fin.measurable_mirN _).comp measurable_fst).prodMk ((N72_4Fin.meas_mf _).comp measurable_snd)
  rw [← N72_4Fin.mirror_law hp] at hA
  filter_upwards [ae_of_ae_map hm.aemeasurable hA, N72_3Fin.pairStep p hp _ (N72_3Fin.ae_frozen hp ((N72_3Fin.soundStep_of N72_3Fin.used72 p hp).mono fun r h => h.life))]
    with x h1 h2 g hg
  rw [N72_3Fin.rev_eq h2, N72_4Fin.mf_unique hg]
  exact h1

end IGBlueprint.Lib.N72_5Fin
