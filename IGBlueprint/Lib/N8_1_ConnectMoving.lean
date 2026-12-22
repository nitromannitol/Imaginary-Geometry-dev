import IGBlueprint.Lib.N8_1_ConnectSite
import IGBlueprint.Lib.N8_1_PassCases
import IGBlueprint.Lib.N42_1RootCode
import IGBlueprint.Lib.N8_1_RootMarks
import IGBlueprint.Lib.N8_1_MovingTail

/-!
# The words after the connecting step move again (8.1, card 13).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1StageAlign

open IGBlueprint IGBlueprint.Lib N8_2PassPrem N7_3Base
open InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData N42_1RootCode

theorem connect_moving {k : ℝ} {s : Side} {w : Word} {v : ℕ → Word}
    (hw : PassWordOK k s w) (hv : ∀ n, PassWordOK k s (v n)) (hm : PassMoving w v)
    (hne : (w.sites s ∩ s.ray).Nonempty) :
    ∃ N : ℕ, PassMoving (root k w (N7_3Geometry.connectX s w))
      (fun n => root k (v (n+N)) (N7_3Geometry.connectX s (v (n+N)))) := by
  obtain ⟨f, h0, ht, he, ho⟩ := pass_sites hw.1 hm
  obtain ⟨hxm, hev, -⟩ := connect_site hw.1 h0 ht he ho hne
  set x := N7_3Geometry.connectX s w with hx
  have hxb : x ∈ w.breaks := by
    obtain ⟨b, hb⟩ := hxm.1
    rw [Word.breaks, Finset.mem_insert, List.mem_toFinset, List.mem_map]
    refine Or.inr ⟨(x,b), ?_, rfl⟩
    rw [List.mem_append]
    cases s
    · exact Or.inl hb
    · exact Or.inr hb
  refine moving_tail (w := root k w x)
    (v := fun n => root k (v n) (N7_3Geometry.connectX s (v n)))
    (f := fun n y => f n (y + x) - f n x) (fun y => ?_) (Eventually.of_forall fun n => by simp) ?_
  · simpa using (ht (y + x)).sub (ht x)
  · filter_upwards [ho, hev] with n hn hc d
    rw [hc]
    exact root_marks (h0 n) (he n) hn hw.1 (hv n).1 hxb d

end IGBlueprint.Lib.N8_1StageAlign
