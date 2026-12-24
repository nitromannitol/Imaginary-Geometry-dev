import IGBlueprint.Lib.N78_MzjOpj
import IGBlueprint.Lib.N78_1FinPos

/-! Node 78.1: `opening` and `positive` without hypotheses. `tipsFreeAE` is the join of the other group (`Lib/N78_1Opening.lean`, team/x2, 85702cb5, l. 8061 to
8081, unchanged); the pieces of 77.4 and 77.5 are ours. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.E3

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

section
attribute [-instance] IGBlueprint.curveTopology

/-- `tips_free` of node 77.5 at the levels `u + s, u + t`. -/
theorem tipsFreeAE (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) : TipsFreeAE P u := by
  intro s t
  have hgeo := geometry_ae p P hp hP u hu
  have h := Lib.N77_5Tips.tips_free p hp P hP hgeo (u + (s:ℝ)) (u + (t:ℝ))
    (Z₁ := fun A => (Lib.N77_5RayMeas.prefMap (u + (s:ℝ)) A).finish)
    (Z₂ := fun A => invert (Lib.N77_5RayMeas.prefMap (u + (t:ℝ)) (invertedReverse A)).finish)
    (Lib.N1_1.measurable_finish.comp (Lib.N77_5RayMeas.measurable_prefMap _))
    (Lib.SphereTopology.continuous_invert.measurable.comp (Lib.N1_1.measurable_finish.comp
      ((Lib.N77_5RayMeas.measurable_prefMap _).comp Lib.N77_5RayMeas.continuous_invertedReverse.measurable)))
    (hgeo.mono fun x hx => by rw [Lib.N77_5RayMeas.prefMap_eq hx.1 hx.2.1])
    (hgeo.mono fun x hx => by
      rw [Lib.N77_5RayMeas.prefMap_eq (Lib.N77_5RayMeas.proper_invertedReverse hx.1) hx.2.2,
        Lib.N77_5Tips.start_invertedReverse])
  filter_upwards [h] with x hx hs
  exact ⟨hx.1 hs.1, hx.2 hs.2.1⟩

end

end IGBlueprint.E3

namespace IGBlueprint.Lib.N78_Mzj

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib

/-- **`opening`**, in the words of `N78_1FinPos`. -/
theorem opening : E3.Opening := fun p P hp hP u hu =>
  opening_of_pieces p P hp hP u hu (fun s t => retained_measurable p P hp hP u hu s t) (geometry_ae p P hp hP u hu)
    (tipsFreeAE p P hp hP u hu) (pair_support_ae p P hp hP u) (cell_positive p hp)

/-- **`positive`**, in the words of `N78_1FinRotDef`. -/
theorem positive : E3.Positive := positive_of opening

end IGBlueprint.Lib.N78_Mzj
