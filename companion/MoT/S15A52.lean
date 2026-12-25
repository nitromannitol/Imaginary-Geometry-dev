import MoT.S15A52L

/-!
# Piece 15.A52: zoom along the arm (`21-thin` 38-127, Lemma `l:armzoom`)

The records of the chain at the contact, for the field `h + b_N`, tend to those of `P_w`. Files:
* A: `transfer`, limits pass between two laws which are close on small σ-algebras; B: the left sector does not see the field near `1`;
* C: the law of the field in the chart of the contact; D: near `0` it is absolutely continuous with respect to the model;
* E: its length, corrected near `1`; F: the banks near the root can be read in the model; G: the reversed arm;
* H: the record is read near the contact; I, J: the limit at a fixed contact; K: contact and arm are independent; L: the integral over the contacts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A52

open MoT.Anc MoT.Sk15

/-- **15.A52, zoom along the arm** (Lemma `l:armzoom`). -/
theorem arm_zoom {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {ℓ : Stage → ℝ≥0 → ℝ≥0} (hℓ : ContactClock γ w ℓ) :
    Reads γ w ℓ (auxLaw γ w) :=
  arm_reads hγ hw hw' hℓ

end MoT.S15A52
