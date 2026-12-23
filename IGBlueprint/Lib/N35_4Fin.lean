import IGBlueprint.Lib.N35_4FinDefs
import IGBlueprint.Lib.N35_4FinCho
import IGBlueprint.Lib.N35_4FinRad

/-!
# Node 35.4: interior polarity below eight

`n35_4` is the frozen statement of 35.4.  It uses no open input: 33.1 and 35.3 are not needed, 21.1
and 35.2 enter through their proofs in the library.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_4Fin

open IGBlueprint

theorem n35_4 (q : ℝ) (hl : 0 < q) (hu : q < 8) :
    (∀ w : Word, w.ordered →
      (∀ z ∈ H, ∀ᵐ c ∂chordal q w, pt z ∉ c.trace) ∧
      ∀ᵐ c ∂chordal q w, volume c.finiteTrace = 0) ∧
    ∀ (a : CircleWord) (b : ℝ), a.legal → -2 < a.total →
      let P := radial q (b/Real.sqrt q) a
      (∀ z ∈ D, z ≠ 0 → ∀ᵐ r ∂P, pt z ∉ r.path.trace) ∧
      ∀ᵐ r ∂P, volume r.path.finiteTrace = 0 :=
  N35_4FinDefs.assemble q
    (fun _ hw _ hz => N35_4FinCho.ae_notMem_chordal hl hu hw (ne_of_gt hz))
    (fun _ hw => N35_4FinCho.ae_volume_chordal hl hu hw)
    (fun _ _ ha hc _ hz hz0 => N35_4FinRad.ae_notMem_radial hl hu ha hc hz hz0)
    (fun _ _ ha hc => N35_4FinRad.ae_volume_radial hl hu ha hc)

end IGBlueprint.Lib.N35_4Fin
