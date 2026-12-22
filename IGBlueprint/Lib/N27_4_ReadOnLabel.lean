import IGBlueprint.Lib.N27_4_AuxOnLabel
import IGBlueprint.Lib.N27_4_NestedRead

/-! The opening graph reads the slot on almost every label (Node 27.4, card 177). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem read_on_label {k : ℝ} (hk : 0 < k) {N : Nest} (hN : N.valid)
    {X : Launch} (hX : X.valid N) {G : Fld N.middle.inside → Curve} (hg : X.agreement N k G)
    {Q : Measure HField} {U : HField → Curve × HField} (ha : HasAuxRead k N X Q U)
    {V : HField → Fld N.middle.inside} (hm : AEMeasurable V Q)
    (he : ∀ᵐ h ∂Q, X.localField N k (U h).2 = V h)
    (hac : Q.map V ≪ openingLaw k N X) :
    ∀ᵐ h ∂Q, G (V h) = X.segment N (U h).1 := by
  obtain ⟨M, Y, J, hM, hY, hw, hj, hd, hsub, hq⟩ := ha
  have h1 := fixed_read hN hM hX hY hw hd hsub hk hg hj
  filter_upwards [ae_of_ae_map hm (hac.ae_le h1), he, hq] with h h3 h4 h5
  exact h3 (U h).2 (U h).1 h5.1 h5.2.1 h4 h5.2.2

end IGBlueprint.Lib.N27_4
