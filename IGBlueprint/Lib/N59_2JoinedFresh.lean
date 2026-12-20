import IGBlueprint.Lib.N59_2FreshPlanarBasis
import IGBlueprint.Lib.N59_2JoinedAccess

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
namespace IGBlueprint.Lib.N59_2

/-- At a genuine joined word, the incoming history has the unique fresh
hydro driver required by the literal boundary-reading definition. -/
theorem joined_freshChart {A Y : Curve} (h0 : ∃ x : ℝ,A.start=realPt x)
    (ha : A.exposedTip) (hY : Y.Simple) (hj : Y.start=A.finish)
    (hPole : Y.finish=pole) (htrace : Y.trace⊆closure half)
    (hdis : Y.trace∩A.trace={A.finish}) : A.freshChart A.driver := by
  obtain ⟨F,hF,r,hr,hH,hflat⟩ := exposed_slit_neighborhood ha hY hj hdis
  have haccess := joined_tip_access ha hY hj hPole htrace hdis
  exact Classical.epsilon_spec (freshChart_of_planar_slit h0 ha F hF hr hH hflat haccess)

end IGBlueprint.Lib.N59_2
