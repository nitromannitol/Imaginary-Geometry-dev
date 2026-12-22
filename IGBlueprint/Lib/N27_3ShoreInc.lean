import IGBlueprint.Lib.N27_3ShoreTests
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N42_1Translation
import IGBlueprint.Lib.N5_2Y

/-! The incoming line's own reference graphs read the incoming curve. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N27_3
open InteractingSLE LocalExt

/-- Piece 5: the reference graphs decode the incoming line in its own field. -/
theorem shore_inc {k : ℝ} (hk : 0 < k) (g : GatePair) (hg : g.valid k)
    (F : Set Nest) (hF : F.Countable) (hv : ∀ N ∈ F, N.valid) :
    ∀ᵐ h ∂g.steps.law, ∀ M ∈ F, PlainNest k (incWord k g) M →
      refG k M (restrictField M.middle.inside (startField k g.y g.β h)) =
        idSeg M (incCurve k g h) := by
  have hw : (incWord k g).ordered := N5_2.word_ordered g.steps k g.y g.β
  have hlaw := N42_1WordField.word_flow_field_law hg.1 hk g.y g.β
  change g.steps.law.map (InteractingSLE.Exist.flowField g.y (g.β * chi k)) =
    (incWord k g).field k at hlaw
  refine (ae_ball_iff hF).2 fun M hM => ?_
  by_cases hP : PlainNest k (incWord k g) M
  swap
  · exact Eventually.of_forall fun h h' => absurd h' hP
  have hN := hv M hM
  have h1 := (refG_ae hk hN hP.1 hP.2).2
  rw [show (N4_6.idLaunch (incWord k g)).word = incWord k g from rfl,
    paired_eq_map_graph hk hw] at h1
  have h2 := ae_of_ae_map
    ((N5_4.fieldGraph_graphPath hk hw).1.prodMk measurable_id).aemeasurable h1
  rw [← hlaw] at h2
  filter_upwards [ae_of_ae_map
    (InteractingSLE.Exist.measurable_flowField g.y _).aemeasurable h2] with h hh _
  have e : startField k g.y g.β h = InteractingSLE.Exist.flowField g.y (g.β * chi k) h :=
    N42_1Translation.pullAdd_translate g.y (g.β * chi k) h
  rw [idLaunch_localField hN, idLaunch_segment] at hh
  unfold incCurve
  rw [e]
  exact hh

end IGBlueprint.Lib.N27_3
