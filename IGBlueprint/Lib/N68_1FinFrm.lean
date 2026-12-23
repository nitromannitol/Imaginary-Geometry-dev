import IGBlueprint.Lib.N68_1FinDefs
import IGBlueprint.Lib.N64_2FinBan

/-!
# Node 68.1: the walks of the frame

`frameStep`: from the band of 64.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N64_2Fin (Typ typ_ae crd par_cont I_mem)
open IGBlueprint.Lib.N47_2Fin (dth_roundIn strip_roundIn)

theorem frameStep : FrameStep := fun K w e hK hw he h0 => by
  filter_upwards [typ_ae hK hw he h0] with g h
  have hp : graphPath K (TargetFrame.v ⟨K, w, e, g⟩) (TargetFrame.h ⟨K, w, e, g⟩) = crd K w e g := h.path
  refine ⟨h.banded hK he h0, ?_, ?_, ?_⟩
  · rw [hp]; exact h.crd_chord
  · rw [hp]; exact h.ord
  · rw [← h.x_map he h0]
    have hK' : IsCompact (closure half) := isClosed_closure.isCompact
    have hD : IsCompact (closure disc) := isClosed_closure.isCompact
    have hs := strip_roundIn I_mem
    have hm : MapsTo (roundIn Complex.I) (closure half) (closure disc) := fun x hx => by
      rw [(N38_1Fin.frontier_strip hs).2.1]; exact mem_image_of_mem _ hx
    show _ = ((graphPath K _ _).map (roundIn Complex.I)).map _
    rw [hp, N17_2Chart.map_map hK' hD h.crd_chord.2.2 hs.1.1.2 hm (par_cont he h0).continuousOn]
    refine N17_2Chart.map_congr h.crd_chord.2.2 fun x hx => ?_
    show _ = TargetFrame.f _ (diskToHalf _ (roundIn _ x))
    rw [(dth_roundIn I_mem hx).2]

end IGBlueprint.Lib.N68_1Fin
